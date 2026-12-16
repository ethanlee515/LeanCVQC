import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeOrderMean
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodePauliReadout

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev UseLabels := Fin 14 → UseDecodedRecord
private abbrev BellLabels := Fin 11 → BellLabel
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : UseLabels) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

private theorem currentOrder_output_bound {W O B D U : Type*}
    [Fintype O] [Fintype B] [Fintype D] [Fintype U] {A : B → Type*} [∀ b, Fintype (A b)]
    (accept : Finset W) (keep : B → U → Prop) (selected : B → U)
    (hKeep : ∀ b o, keep b o ↔ o = selected b)
    (f : (b : B) → A b → D → W → U → O → ℂ)
    (charge : (b : B) → A b → D → W → ℝ)
    (h : ∀ b a d w o, (∑ u, (f b a d w o u).re) ≤ charge b a d w) :
    (∑ o : U, ∑ u, ((∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D,
      if keep b o then f b a d w o else 0) u).re) ≤
      ∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D, charge b a d w := by
  let value (o : U) (w : W) (b : B) (a : A b) (d : D) :=
    if keep b o then ∑ u, (f b a d w o u).re else 0
  have hRe :
      (∑ o : U, ∑ u, ((∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D,
        if keep b o then f b a d w o else 0) u).re) =
      ∑ o : U, ∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D, value o w b a d := by
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [Finset.sum_apply,Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun decoded _ => ?_
    by_cases h : keep b o
    · simp only [value,if_pos h]
    · simp only [value,if_neg h,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
  rw [hRe,Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  simp only [value,hKeep]
  let o := selected b
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun t _ ht => if_neg ht),if_pos rfl]
  exact h b a d w o

private theorem selectedOutput_nonneg {W O B D : Type*} [Fintype B] [Fintype D] {A : B → Type*} [∀ b, Fintype (A b)]
    (accept : Finset W) (keep : B → D → Prop) (f : (b : B) → A b → D → W → O → ℂ)
    (h : ∀ b a d w o, 0 ≤ (f b a d w o).re) (o : O) :
    0 ≤ ((∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D, if keep b d then f b a d w else 0) o).re := by
  simp only [Finset.sum_apply,Complex.re_sum]
  refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun d _ => ?_
  by_cases hk : keep b d
  · rw [if_pos hk]
    exact h b a d w o
  · simp only [if_neg hk,Pi.zero_apply,Complex.zero_re,le_refl]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The sum over current original order bits of positive selected
readers of one fixed ciphertext cell is bounded by its unselected
trace read. The outside and clear columns are held fixed. -/
theorem originalNodePauliReadout_orderTrace_le {n : ℕ} {O : Type*} [Fintype O]
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Order → Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] (O → ℂ))
    (hRead : ∀ o (A : Matrix (Qubits n) (Qubits n) ℂ), A.PosSemidef →
      (∑ u, (read o A u).re) ≤ A.trace.re) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let N := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (P.originalNodeEncoderOuter node member split tr F G)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let sample (b : UseLabels) (y : Outcomes v split tr π raw b) (decoded : BellLabels) (w : Syn v) :=
      P.originalNodeOutsideBellSlice node member split tr π cap (originalNodeFieldSuffix F 143) raw b q y (w+s.1)
        decoded d records (originalPlacedTailReports v cap F) N live ψ out
    let keep (o : Order) (b : UseLabels × BellLabels) :=
      ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)
    (∑ o : Order, ∑ u, (P.originalNodePauliReadout node member split tr π cap F q s d G live ψ out (read o) (keep o) u).re) ≤
      ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : UseLabels, ∑ y : Outcomes v split tr π raw b,
        ∑ decoded : BellLabels, (sample b y decoded w).trace.re := by
  intro raw N records sample keep
  have hPSD (b : UseLabels) (y : Outcomes v split tr π raw b) (decoded : BellLabels) (w : Syn v) :
      (sample b y decoded w).PosSemidef :=
    P.originalNodeOutsideBellSlice_posSemidef node member split tr π cap (originalNodeFieldSuffix F 143) raw b q y
      (w+s.1) decoded d records (originalPlacedTailReports v cap F) N live ψ out
  unfold originalNodePauliReadout
  apply currentOrder_output_bound (nativeOriginalSyndromeAccept v π)
    (fun b o => ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (o i))
    (fun b => (NativeCCZRun.originalNodeSelectedOrderEquiv b).symm (member node))
    (fun b o => NativeCCZRun.originalNodeSelectedOrderEquiv_iff b (member node) o)
    (fun b y decoded w o => read o (sample b y decoded w)) (fun b y decoded w => (sample b y decoded w).trace.re)
    (fun b y decoded w o => hRead o _ (hPSD b y decoded w))

/-- Every actual selected Pauli contribution has nonnegative real
mass under its positive accepted suffix. -/
theorem originalNodePauliReadout_re_nonneg {n : ℕ} {O : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] (O → ℂ)) (keep : UseLabels × BellLabels → Prop)
    (hRead : ∀ A : Matrix (Qubits n) (Qubits n) ℂ, A.PosSemidef → ∀ o, 0 ≤ (read A o).re)
    (o : O) :
    0 ≤ (P.originalNodePauliReadout node member split tr π cap F q s d G live ψ out read keep o).re := by
  let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
  let N := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
    (P.originalNodeEncoderOuter node member split tr F G)
  let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
  let sample (b : UseLabels) (y : Outcomes v split tr π raw b) (decoded : BellLabels) (w : Syn v) :=
    P.originalNodeOutsideBellSlice node member split tr π cap (originalNodeFieldSuffix F 143) raw b q y (w+s.1)
      decoded d records (originalPlacedTailReports v cap F) N live ψ out
  have hPSD (b : UseLabels) (y : Outcomes v split tr π raw b) (decoded : BellLabels) (w : Syn v) :
      (sample b y decoded w).PosSemidef :=
    P.originalNodeOutsideBellSlice_posSemidef node member split tr π cap (originalNodeFieldSuffix F 143) raw b q y
      (w+s.1) decoded d records (originalPlacedTailReports v cap F) N live ψ out
  unfold originalNodePauliReadout
  exact selectedOutput_nonneg (nativeOriginalSyndromeAccept v π) (fun b d => keep (b,d))
    (fun b y decoded w => read (sample b y decoded w)) (fun b y decoded w => hRead _ (hPSD b y decoded w)) o

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
