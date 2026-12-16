import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeLowCells
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalArbitraryCCZRoot

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 11700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

/-- The original node retains a low clear row if its first applicable
high fault has not occurred. Several bad children use the arbitrary arm. -/
def originalCCZNodeLow (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (q : Mask v)
    (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) : Option (Fin 14) → Prop
  | none => True
  | some i => firstOneBadHighRead v split i (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none

/-- A high branch has a distinguished child and an actual first-high
read in the original use and decoder schedule. -/
theorem originalCCZNodeFirstHigh_of_not_low {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) (bad : Option (Fin 14))
    (h : ¬originalCCZNodeLow v split q s d bad) :
    ∃ i, bad = some i ∧ ∃ j, firstOneBadHighRead v split i (nativeUseLayerTapeTable v q)
      ((nativeOriginalSyndromeMaskEquiv v).symm s) (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j := by
  cases bad with
  | none => exact (h trivial).elim
  | some i =>
    let first := firstOneBadHighRead v split i (nativeUseLayerTapeTable v q)
      ((nativeOriginalSyndromeMaskEquiv v).symm s) (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))
    have hFirst : first ≠ none := h
    cases he : first with
    | none => exact (hFirst he).elim
    | some j => exact ⟨i,rfl,j,he⟩

/-- The normalized clear survivor carries unit mass in each strict row. -/
theorem originalCCZNodeRefinementParent_mass {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (fallback : RegisterBasis v 3 → ℂ)
    (hFallback : nativePlainMass fallback = 1) (bad : Option (Fin 14))
    (z : OriginalCCZNodeRefinement split tr π cap F raw bad) :
    nativePlainMass (originalCCZNodeRefinementParent split tr π cap F raw q s d clear fallback z) = 1 := by
  rcases bad with i|i
  · obtain ⟨b,y,w,decoded,z,a,l⟩ := z
    exact (originalUnitParent_factor _ fallback hFallback).2.2
  · exact authenticatedMagicColumn_weight _ _

theorem originalPaddedChildColumn_mulVec {v : ℕ} (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v 3) (φ : RegisterBasis v 3 → ℂ) :
    packetBankPadMatrix π key *ᵥ φ = originalPaddedChildColumn π key φ :=
  funext (packetBankPadMatrix_mulVec π key φ)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The ciphertext operator for a low public history keeps the exact
logical reconstruction when the node has at most one bad child. -/
noncomputable def originalCCZNodeRetainedOperator {n : ℕ}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (cap : ℕ) (F : NativePacketPathFields n)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (bad : Option (Fin 14)) : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ :=
  let Q := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
    (P.originalNodeEncoderOuter node member split tr F G)
  match bad with
  | none => Q
  | some i => Q * originalDecoderRetainedPauli (originalDecoderReconstructedOutsidePauli i ((nativeOriginalSyndromeMaskEquiv v).symm s))

end CCZGlobalPreparationLayout
end QSampVerif.TriorthogonalCCZ
