import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighOrderMean
import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralFirstHighBudget
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHiddenState

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (j : Roots R) (node : CCZTreeNode depth)
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Pads (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

private theorem average_re_sum {A O : Type*} [Fintype A] [Fintype O] (f : A → O → ℂ) :
    (∑ z : O, (((Fintype.card A : ℂ)⁻¹ • ∑ a : A, f a) z).re) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∑ z : O, (f a z).re := by
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_sum,← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- At one fixed disclosed member the actual reader can vary with its
entire private order word. Its uniform current order average draws
from exactly one original unchecked support charge. -/
def OriginalCCZForestHighCellAverageSpec {before after : List PreparationTreeKind} {O : Type*} [Fintype O]
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (seed : Pads (C := C) (lam := lam) R member (rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Roots R → QState ambient) (blank : QState ambient)
    (leaf : Roots R → Fin (14^depth) → Bool)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (F : NativePacketPathFields P.n) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Fin 14)
    (read : Order → Pads (C := C) (lam := lam) R member (rank R j node+1) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (actual : Order → O → ℂ) : Prop :=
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
  let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (a i)
  let T := Pads (C := C) (lam := lam) R member (k+1)
  letI : Fintype T := Fintype.ofFinite _
  L.HasGeometry → R.OriginalCCZForestClearInvariant leaf k clear →
  (∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π) →
  (∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes) →
  (∀ (i : Roots R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u)) →
  (∀ a u, place (.inr a,u) = fresh (a,u)) →
  (∀ z : Qubits ambient, ξ (ambientPacketBasis all z).2 = (∏ i : Roots R, retired i z) * blank z) →
  (∀ a, SupportedAwayFrom (Set.range p) (out a)) →
  Disjoint (Set.range p) (Set.range outside) →
  Set.range all = Set.range p ∪ Set.range outside →
  Set.range advance = Set.range (Q.originalNodeDecoderActivePlace node (member j)) ∪ Set.range outside →
  (∀ z ∈ node.retiredNodePackets (member j), ∀ u, Q.place (z,u) ∉ Set.range advance) →
  R.originalCCZNodeBadIndex leaf j node = some bad →
  (∀ o p (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ), ρ.PosSemidef → (∑ u, (read o p ρ u).re) ≤ ρ.trace.re) →
  (∀ o, actual o = if NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d (some bad) then
    (Fintype.card T : ℂ)⁻¹ • ∑ t : T,
      Q.originalNodePauliReadout node (member j) split tracks R.π cap F q s d G (D t).1 ψ (out (D t).2) (read o t)
        (fun b => ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i))
    else 0) →
  (Fintype.card Order : ℝ)⁻¹ * ∑ o, ∑ z, (actual o z).re ≤
    if originalNodeHighUnchecked v split bad q s d R.π then
      (Fintype.card Order : ℝ)⁻¹ * ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        Q.originalNodeLiteralPlacedCharge node (member j) split tracks cap F q s d all advance ξ G i l
    else 0

/-- The exact selected high readers, summed across the independent
current orders, give the pointwise input of the original high budget. -/
theorem originalCCZForestHighCellAverage_le {before after : List PreparationTreeKind} {O : Type*} [Fintype O]
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (seed : Pads (C := C) (lam := lam) R member (rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Roots R → QState ambient) (blank : QState ambient)
    (leaf : Roots R → Fin (14^depth) → Bool)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (F : NativePacketPathFields P.n) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Fin 14)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (opened : OriginalNodeOpenedKeys v) (nodeOrder : Order)
    (read : Order → Pads (C := C) (lam := lam) R member (rank R j node+1) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (actual : Order → O → ℂ) :
    OriginalCCZForestHighCellAverageSpec R member j node Q L seed hSlots clear order fresh retired blank leaf place F q s d G bad read actual := by
  delta OriginalCCZForestHighCellAverageSpec
  intro k cap J all outside advance ξ p D out ψ T
  letI : Fintype T := Fintype.ofFinite _
  intro hGeom hClear hCode hTape hPlace hFresh hξ hOut hApart hAll hNext hRet hBad hRead hActual
  by_cases hHigh : NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d (some bad)
  · obtain ⟨b,hb,first,hFirst⟩ := originalCCZNodeFirstHigh_of_not_low split q s d (some bad) hHigh.2
    have hb' : bad = b := Option.some.inj hb
    subst b
    let support := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) first
    have hGuard : originalNodeHighUnchecked v split bad q s d R.π ↔
        support.map R.π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) first).unchecked := by
      constructor
      · rintro ⟨f,hf,hs⟩
        have hf' := Option.some.inj (hf.symm.trans hFirst)
        subst f
        exact hs
      · intro hs
        exact ⟨first,hFirst,hs⟩
    have hBound := originalSelectedHighCell_orderMean_le R member j node Q L hGeom seed hSlots clear order fresh retired blank
      leaf hClear hCode hTape place hPlace hFresh F q s d G bad hBad aux opened nodeOrder first hFirst hHigh.1.2
      read hRead hξ hOut hApart hAll hNext hRet
    have hRow (o : Order) : (∑ z, (actual o z).re) = (Fintype.card T : ℝ)⁻¹ * ∑ t : T, ∑ z,
        (Q.originalNodePauliReadout node (member j) split tracks R.π cap F q s d G (D t).1 ψ (out (D t).2) (read o t)
          (fun b => ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)) z).re := by
      rw [hActual o,if_pos hHigh]
      exact average_re_sum _
    simp only [hRow,← Finset.mul_sum,hGuard]
    by_cases hs : support.map R.π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) first).unchecked
    · simpa only [support,if_pos hs] using hBound
    · simpa only [support,if_neg hs,mul_zero] using hBound
  · simp only [hActual,if_neg hHigh,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero,mul_zero]
    split
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        Q.originalNodeLiteralPlacedCharge_nonneg node (member j) split tracks cap F q s d all advance ξ G i l)
    · exact le_rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
