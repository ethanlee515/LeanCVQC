import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureOutside
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRefineInvariant
import Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideFirstHighReadout

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Root R → CCZPublicMembers depth)
variable (j : Root R) (node : CCZTreeNode depth)

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Pads (lam : ℕ) (C : TargetCircuit) (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

attribute [local irreducible] packetBankPadMatrix NativeCCZRun.originalCCZForestOutsideClearProduct
  NativeCCZRun.originalCCZForestExterior NativeCCZRun.originalCCZForestPlaceOn pureNodeOutside

/-- The first-high contribution of a fixed original raw and Pauli cell,
summed over its authentic next pads, is bounded by the same literal
placed charge as the retained low cells. -/
theorem originalSelectedHighCell_read_le {before after : List PreparationTreeKind} {O : Type*} [Fintype O]
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry) (seed : Pads R member lam C (rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (leaf : Root R → Fin (14^depth) → Bool)
    (hClear : R.OriginalCCZForestClearInvariant leaf (rank R j node) clear)
    (code : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (hPlace : ∀ (i : Root R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u))
    (hFresh : ∀ a u, place (.inr a,u) = fresh (a,u))
    (F : NativePacketPathFields P.n) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Fin 14)
    (hBad : R.originalCCZNodeBadIndex leaf j node = some bad)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (opened : OriginalNodeOpenedKeys v)
    (nodeOrder : Fin 14 → Fin 3 → Bool) (high : Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some high)
    (hWidth : ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take (V.msgBound x)).length)
    (keep : Labels → Prop)
    (read : Pads R member lam C (rank R j node+1) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (hRead : ∀ p (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ), ρ.PosSemidef → (∑ o, (read p ρ o).re) ≤ ρ.trace.re) :
    let k := rank R j node
    let cap := V.msgBound x
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k member)
    let outside := R.originalCCZForestPlaceOn place J
    let advance := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C (k+1) member)
    let ξ := R.originalCCZForestExterior all retired blank
    let p := Q.fullBankPlace node (member j)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let out := pureNodeOutside R member j node L seed hSlots clear order fresh retired blank
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let BF := originalNodeFieldSuffix F 143
    let cc (a : Fin 14) := clear j (node.childSource a)
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i, cc i (a i)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let N := Q.originalNodeCompressedCiphertextOperator node (member j) split tracks cap F q s d
      (Q.originalNodeEncoderOuter node (member j) split tracks F G)
    let support := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) high
    letI : Fintype (Pads R member lam C (k+1)) := Fintype.ofFinite _
    (∀ z : Qubits ambient, ξ (ambientPacketBasis all z).2 = (∏ i : Root R, retired i z) * blank z) →
    (∀ a, SupportedAwayFrom (Set.range p) (out a)) →
    Disjoint (Set.range p) (Set.range outside) →
    Set.range all = Set.range p ∪ Set.range outside →
    Set.range advance = Set.range (Q.originalNodeDecoderActivePlace node (member j)) ∪ Set.range outside →
    (∀ z ∈ node.retiredNodePackets (member j), ∀ u, Q.place (z,u) ∉ Set.range advance) →
    (Fintype.card (Pads R member lam C (k+1)) : ℝ)⁻¹ * (∑ t : Pads R member lam C (k+1),
       ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tracks R.π raw b,
        ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
          ∑ o, (read t (Q.originalNodeOutsideBellSlice node (member j) split tracks R.π cap BF raw b q y (w+s.1)
            decoded d records (originalPlacedTailReports v cap F) N (D t).1 ψ (out (D t).2)) o).re else 0) ≤
      if support.map R.π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) high).unchecked then
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          Q.originalNodeLiteralPlacedCharge node (member j) split tracks cap F q s d all advance ξ G i l
      else 0 := by
  intro k cap J all outside advance ξ p D out raw BF cc ψ records N support
  letI : Fintype (Pads R member lam C (k+1)) := Fintype.ofFinite _
  intro hξ hOut hApart hAll hNext hRetired
  let φ := R.originalCCZForestOutsideClearProduct member j node
    (R.originalCCZForestPreparedOutsideGroup (L.witness seed).layout L.originalJobs member j node gates reports hSlots clear order)
  let key : (J → Pad (Positions v)) ≃ RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) :=
    Equiv.arrowCongr (R.originalCCZForestSlotsIndex J) (Equiv.refl _)
  have ⟨hNorm,hOutside⟩ := pureNodeOutside_uniform R member j node L geometry seed hSlots clear order fresh retired blank
    leaf hClear code hOrder place hPlace hFresh hξ
  let E := originalCCZOutsideReferenceEquiv p outside all hApart hAll
  let word (l : RegisterKeys v _) := out (key.symm l)
  have hWord (l : RegisterKeys v _) (r : AmbientPacketReference p) :
      word l ((Q.fullNodeBankBasis node (member j)).symm (0,r)) =
        (packetBankPadMatrix R.π l *ᵥ φ) (E r).1 * ξ (E r).2 := by
    let z := (Q.fullNodeBankBasis node (member j)).symm (0,r)
    have hz : (ambientPacketBasis p z).2 = r :=
      congrArg Prod.snd ((Q.fullNodeBankBasis node (member j)).apply_symm_apply (0,r))
    have hChart := originalCCZOutsideReferenceChart_at p outside all hApart hAll z
    change E (ambientPacketBasis p z).2 = _ at hChart
    rw [hz] at hChart
    have h := hOutside (key.symm l) z
    change word l z = (packetBankPadMatrix R.π (key (key.symm l)) *ᵥ φ) (ambientPacketBasis outside z).1 *
      ξ (ambientPacketBasis all z).2 at h
    rw [key.apply_symm_apply] at h
    change word l z = (packetBankPadMatrix R.π l *ᵥ φ) (E r).1 * ξ (E r).2
    rw [congrArg Prod.fst hChart,congrArg Prod.snd hChart]
    exact h
  have hMagic := (R.originalCCZForestClearInvariant_child leaf clear j node hClear bad).1
  have hChild : ψ = fun a => originalNodeOneBadChildColumn v bad (cc bad) (fun _ : Unit => 1) a () := by
    funext a
    let f (i : Fin 14) := cc i (a i)
    change (∏ i, f i) = _
    rw [Fintype.prod_eq_mul_prod_compl bad]
    unfold originalNodeOneBadChildColumn
    rw [mul_one,Finset.prod_subtype ({bad}ᶜ) (fun i => by simp : ∀ i, i ∈ ({bad}ᶜ : Finset (Fin 14)) ↔ i ≠ bad) f]
    apply congrArg (cc bad (a bad) * ·)
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrFun (R.originalCCZNodeBadIndex_other leaf clear j node hClear bad hBad i.val i.prop) (a i)
  let T := Pads R member lam C (k+1)
  let LKey := RegisterKeys v 3
  let OKey := RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node)
  let Z : T ≃ OKey × LKey := (D.trans ((Equiv.refl LKey).prodCongr key)).trans (Equiv.prodComm _ _)
  let r (a : OKey) (l : LKey) := read (Z.symm (a,l))
  let value (a : OKey) (l : LKey) (w : Syn v) (b : Fin 14 → UseDecodedRecord)
      (y : Outcomes v split tracks R.π raw b) (decoded : Fin 11 → BellLabel) :=
    ∑ o, (r a l (Q.originalNodeOutsideBellSlice node (member j) split tracks R.π cap BF raw b
      q y (w+s.1) decoded d records (originalPlacedTailReports v cap F) N l ψ (word a)) o).re
  have hMean :
      (Fintype.card T : ℝ)⁻¹ * (∑ t : T, ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b, ∑ y, ∑ decoded,
        if keep (b,decoded) then value (Z t).1 (Z t).2 w b y decoded else 0) =
      (Fintype.card OKey : ℝ)⁻¹ * ∑ a : OKey, ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b, ∑ y, ∑ decoded,
        if keep (b,decoded) then (Fintype.card LKey : ℝ)⁻¹ * ∑ l : LKey, value a l w b y decoded else 0 := by
    rw [show Fintype.card T = Fintype.card (OKey × LKey) from Fintype.card_congr Z, Fintype.card_prod, Nat.cast_mul, mul_inv]
    let fn (a : OKey × LKey) := ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b, ∑ y, ∑ decoded,
      if keep (b,decoded) then value a.1 a.2 w b y decoded else 0
    rw [show (∑ t : T, fn (Z t)) = ∑ a, fn a from Fintype.sum_equiv Z _ _ fun _ => rfl]
    simp only [Fintype.sum_prod_type,fn,mul_assoc]
    apply congrArg (fun t : ℝ => (Fintype.card OKey : ℝ)⁻¹ * t)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun decoded _ => ?_
    by_cases h : keep (b,decoded) <;> simp only [h,if_true,if_false,mul_zero,Finset.sum_const_zero]
  have hBound := Q.originalNodeOutsideFirstHighReadout_le node (member j) split tracks cap F bad q s d
    (fun _ => aux) (fun _ => cc bad) (fun _ => opened) nodeOrder all outside advance hApart hAll hNext hRetired
    (fun _ => φ) (fun _ => hNorm) ξ G hWidth R.π hMagic.le high hFirst word (fun a => hOut (key.symm a)) r
    (fun a l => hRead (Z.symm (a,l))) keep hWord
  rw [← hChild] at hBound
  refine le_trans (le_of_eq ?_) hBound
  refine Eq.trans ?_ hMean
  apply congrArg ((_ : ℝ)⁻¹ * ·)
  refine Finset.sum_congr rfl fun t _ => ?_
  have hl : (Z t).2 = (D t).1 := rfl
  have ha : key.symm (Z t).1 = (D t).2 := key.symm_apply_apply _
  have ht : Z.symm ((Z t).1,(Z t).2) = t := Z.symm_apply_apply t
  simp only [value,r,word,ht]
  rw [hl,ha]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
