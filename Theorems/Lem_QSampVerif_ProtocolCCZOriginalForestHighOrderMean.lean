import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighOrder
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighReadout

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

private abbrev Order := Fin 14 → Fin 3 → Bool

/-- Average positive first-high continuation readers over the current
private original order while keeping the visible physical members.
The contribution has the one actual order cost and the same
unchecked original support bound. -/
theorem originalSelectedHighCell_orderMean_le {before after : List PreparationTreeKind} {O : Type*} [Fintype O]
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
    (read : Order → Pads R member lam C (rank R j node+1) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (hRead : ∀ o p (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ), ρ.PosSemidef → (∑ u, (read o p ρ u).re) ≤ ρ.trace.re) :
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
    (Fintype.card Order : ℝ)⁻¹ * ((Fintype.card (Pads R member lam C (k+1)) : ℝ)⁻¹ *
      ∑ o : Order, ∑ t : Pads R member lam C (k+1), ∑ u,
        (Q.originalNodePauliReadout node (member j) split tracks R.π cap F q s d G (D t).1 ψ (out (D t).2) (read o t)
          (fun b => ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)) u).re) ≤
      (Fintype.card Order : ℝ)⁻¹ *
      (if support.map R.π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) high).unchecked then
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          Q.originalNodeLiteralPlacedCharge node (member j) split tracks cap F q s d all advance ξ G i l
      else 0) := by
  intro k cap J all outside advance ξ p D out raw BF cc ψ records N support
  letI : Fintype (Pads R member lam C (k+1)) := Fintype.ofFinite _
  intro hξ hOut hApart hAll hNext hRetired
  let traceRead : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Unit → ℂ) :=
    LinearMap.pi fun _ => Matrix.traceLinearMap (Qubits P.n) ℂ ℂ
  have hTrace (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) : (∑ u : Unit, (traceRead ρ u).re) = ρ.trace.re := by
    simp only [traceRead,Fintype.sum_unique,LinearMap.pi_apply,Matrix.traceLinearMap_apply]
  have hBound := originalSelectedHighCell_read_le R member j node Q L geometry seed hSlots clear order fresh retired blank
    leaf hClear code hOrder place hPlace hFresh F q s d G bad hBad aux opened nodeOrder high hFirst hWidth
    (fun _ => True) (fun _ => traceRead) (fun _ ρ _ => (hTrace ρ).le) hξ hOut hApart hAll hNext hRetired
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ hBound
  rw [Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun t _ => ?_
  refine (Q.originalNodePauliReadout_orderTrace_le node (member j) split tracks R.π cap F q s d G (D t).1 ψ
    (out (D t).2) (fun o => read o t) (fun o => hRead o t)).trans_eq ?_
  simp only [if_true,hTrace,cap,D,ψ,out,cc]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
