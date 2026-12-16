import Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideFirstHighReadout

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) := ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
  (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- An incomplete original Bell word has no strict clear refinement,
so its exact, potentially first-high physical slice vanishes. -/
theorem originalNodeOutsideBellSlice_eq_zero_of_width {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (q : Mask v)
    (y : Outcomes v split tr π raw b) (s : Syn v) (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (live : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (h : ¬(∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)) :
    P.originalNodeOutsideBellSlice node member split tr π cap F raw b q y s decoded d records tail Q live ψ out = 0 := by
  have hNone : IsEmpty (OriginalDecoderLabelOutcomes π cap F decoded) := ⟨fun z =>
    h (originalDecoderLabelOutcomes_width π cap F decoded z)⟩
  letI := hNone
  simp only [originalNodeOutsideBellSlice,Fintype.sum_empty]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
