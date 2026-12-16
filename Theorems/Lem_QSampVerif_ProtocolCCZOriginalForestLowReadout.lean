import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReadSurvivor
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureNativeRead
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeTransition

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 17000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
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

/-- At a fixed admitted physical raw path, each low Pauli cell is an
exact weighted sum of the original succeeding uniform-pad readouts. -/
theorem originalSelectedLowCell_read_next {before after : List PreparationTreeKind} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y]
    (Q : CCZGlobalPreparationLayout v depth ambient before after) (hChart : Q.place = (R.rootAt j).layout.place)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geom : L.HasGeometry)
    (T : OriginalCCZPhysicalBoundaryFamily R member (rank R j node+1) V x start gates reports split tracks lam C)
    (rawPath : Path P (start+rank R j node*Rounds) Rounds) (replay : ReplaysNode R member j node L T rawPath)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hCode : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p q, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness q).layout.tapes)
    (seed : Pads R member lam C (rank R j node))
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (hRet : (R.rootAt j).layout.TreeResidueSupported (member j) (R.originalCCZTreePrefix (rank R j node) j) (retired j))
    (F : NativePacketPathFields P.n) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Option (Fin 14))
    (hClean : ∀ i, bad = some i → ∀ a ≠ i, clear j (node.childSource a) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (hLow : originalCCZNodeLow v split q s d bad) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (opened : OriginalNodeOpenedKeys v) (nodeOrder : Fin 14 → Fin 3 → Bool)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (keep : Labels → Prop)
    (read : Pads R member lam C (rank R j node+1) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Y) :
    let k := rank R j node
    let cap := V.msgBound x
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let BF := originalNodeFieldSuffix F 143
    let cc (a : Fin 14) := clear j (node.childSource a)
    let ψ (x : Fin 14 → RegisterBasis v 3) := ∏ a, cc a (x a)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let out := pureNodeOutside R member j node L seed hSlots clear order fresh retired blank
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tailReport := originalPlacedTailReports v cap F
    let M := Q.originalCCZNodeRetainedOperator node (member j) split tracks cap F q s d G bad
    let K (i : Inactive v) (l : SyndromeRetiredBank v) (a : Alt v) :=
      Q.originalNodeFrontierAmbientOperator node (member j) split tracks records tailReport M i l a
    let N := Q.originalNodeCompressedCiphertextOperator node (member j) split tracks cap F q s d
      (Q.originalNodeEncoderOuter node (member j) split tracks F G)
    let W := originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d cc keep (bad := bad)
    let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d cc fallback (bad := bad)
    let clear' (h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad) :=
      Function.update clear j (Function.update (clear j) (.inr node) (parent h))
    let retired' (i : Inactive v) (l : SyndromeRetiredBank v) :=
      R.originalCCZForestRetiredUpdate member j node Q split tracks retired (records,tailReport,i,l)
    letI : Fintype (Pads R member lam C (k+1)) := Fintype.ofFinite _
    let inv := (Fintype.card (Pads R member lam C (k+1)) : ℂ)⁻¹
    (∀ p : Pads R member lam C (k+1),
      SupportedAwayFrom (Set.range (Q.fullBankPlace node (member j))) (out (D p).2)) →
    inv • (∑ p : Pads R member lam C (k+1),
      ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tracks R.π raw b,
        ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
          read p (Q.originalNodeOutsideBellSlice node (member j) split tracks R.π cap BF raw b q y (w+s.1)
            decoded d records tailReport N (D p).1 ψ (out (D p).2)) else 0) =
      ∑ h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad, (↑(W h) : ℂ) • ∑ i, ∑ l, ∑ a,
        inv • ∑ p : Pads R member lam C (k+1), read p (amplitudeDensity (K i l a *ᵥ
          R.originalCCZForestPureKet (T.witness p).layout T.originalJobs (k+1) member gates reports hSlots
            (clear' h) (occupiedPadValue p) order fresh (retired' i l) blank)) := by
  intro k cap raw BF cc ψ D out records tailReport M K N W parent clear' retired'
  letI : Fintype (Pads R member lam C (k+1)) := Fintype.ofFinite _
  intro inv hOut
  have hNext := originalOutsideParentRows_read_next R member j node Q hChart L geom T rawPath replay hSlots hCode hOrder
    seed clear order fresh retired blank hRet parent W records tailReport M read
  refine Eq.trans ?_ hNext
  apply congrArg (inv • ·)
  apply Finset.sum_congr rfl
  intro p _
  have hLowCells := Q.originalNodeOutsideLowRows_eq node (member j) split tracks R.π cap F q s d aux cc bad hClean
    (D p).1 G hLow opened nodeOrder fallback hFallback (out (D p).2) (hOut p) keep
  have hCell := congrArg (read p) hLowCells
  refine Eq.trans ?_ hCell
  simp only [map_sum,apply_ite,map_zero,BF,raw,records,tailReport,N,ψ]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
