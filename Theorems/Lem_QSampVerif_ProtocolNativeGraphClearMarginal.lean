import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedHiddenSlices

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12500

namespace QSampVerif

open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {X Z : I → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]

/-- Selecting some original copies and forgetting some coordinates in
each one gives the product of their local clear marginals. -/
def graphCopyClearMarginal (keep : I → Prop) (proj : ∀ i, X i → Z i)
    (mass : ∀ i, X i → ℝ) (z : ∀ i : {i // keep i}, Z i.val) : ℝ :=
  ∏ i : {i // keep i}, ∑ x : X i.val, if proj i.val x = z i then mass i.val x else 0

omit [∀ i, Fintype (Z i)] in
/-- The selected-copy marginal is unchanged by carrying every local
decoded and omitted coordinate to another chart. -/
theorem graphCopyClearMarginal_transport {X' Z' : I → Type*} [∀ i, Fintype (X' i)]
    (keep : I → Prop) (basis : ∀ i, X i ≃ X' i) (label : ∀ i, Z i ≃ Z' i)
    (proj : ∀ i, X i → Z i) (proj' : ∀ i, X' i → Z' i)
    (mass : ∀ i, X i → ℝ) (mass' : ∀ i, X' i → ℝ)
    (hProject : ∀ i : {i // keep i}, ∀ x, label i.val (proj i.val x) = proj' i.val (basis i.val x))
    (hMass : ∀ i : {i // keep i}, ∀ x, mass i.val x = mass' i.val (basis i.val x))
    (z : ∀ i : {i // keep i}, Z i.val) :
    graphCopyClearMarginal keep proj mass z =
      graphCopyClearMarginal keep proj' mass' (fun i => label i.val (z i)) := by
  unfold graphCopyClearMarginal
  refine Finset.prod_congr rfl fun i _ => ?_
  let f (x : X' i.val) := if proj' i.val x = label i.val (z i) then mass' i.val x else 0
  refine (Finset.sum_congr rfl (fun x _ => ?_)).trans ((basis i.val).sum_comp f)
  have hEq : proj i.val x = z i ↔ proj' i.val (basis i.val x) = label i.val (z i) := by
    rw [← hProject i x,(label i.val).injective.eq_iff]
  exact if_congr hEq (hMass i x) rfl

/-- The total clear marginal of the selected copies is at most one. -/
theorem graphCopyClearMarginal_sum_le (keep : I → Prop) (proj : ∀ i, X i → Z i)
    (mass : ∀ i, X i → ℝ) (hMass : ∀ i x, 0 ≤ mass i x) (hNorm : ∀ i, ∑ x, mass i x ≤ 1) :
    (∑ z : ∀ i : {i // keep i}, Z i.val, graphCopyClearMarginal keep proj mass z) ≤ 1 := by
  let score (i : {i // keep i}) (v : Z i.val) := ∑ x : X i.val, if proj i.val x = v then mass i.val x else 0
  have normalized (i : {i // keep i}) : (∑ v : Z i.val, score i v) = ∑ x : X i.val, mass i.val x := by
    unfold score
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by simp
  change (∑ z : ∀ i : {i // keep i}, Z i.val, ∏ i, score i (z i)) ≤ 1
  rw [← Fintype.prod_sum score,← Finset.prod_const_one]
  exact Finset.prod_le_prod (fun i _ => by rw [normalized]; exact Finset.sum_nonneg fun x _ => hMass i.val x)
    (fun i _ => (normalized i).trans_le (hNorm i.val))

omit [∀ i, Fintype (Z i)] in
/-- On a fixed selection of local coordinates, gating the discarded
copies by arbitrary inherited conditions can only lower their contribution. -/
theorem graphCopyClearMarginal_fiber_le (keep : I → Prop) (proj : ∀ i, X i → Z i)
    (mass : ∀ i, X i → ℝ) (hMass : ∀ i x, 0 ≤ mass i x) (hNorm : ∀ i, ∑ x, mass i x ≤ 1)
    (z : ∀ i : {i // keep i}, Z i.val) (w : (∀ i, X i) → ℝ)
    (hw : ∀ x, w x ≤ if (∀ i : {i // keep i}, proj i.val (x i.val) = z i) then ∏ i, mass i (x i) else 0) :
    (∑ x, w x) ≤ graphCopyClearMarginal keep proj mass z := by
  let localScore (i : I) (x : X i) := if hi : keep i then if proj i x = z ⟨i,hi⟩ then mass i x else 0 else mass i x
  have factor (x : ∀ i, X i) :
      (if ∀ i : {i // keep i}, proj i.val (x i.val) = z i then ∏ i, mass i (x i) else 0) =
        ∏ i, localScore i (x i) := by
    by_cases hx : ∀ i : {i // keep i}, proj i.val (x i.val) = z i
    · rw [if_pos hx]
      exact Finset.prod_congr rfl fun i _ => by
        by_cases hi : keep i
        · simp only [localScore,dif_pos hi,if_pos (hx ⟨i,hi⟩)]
        · simp only [localScore,dif_neg hi]
    · rw [if_neg hx]
      obtain ⟨i,hi⟩ := not_forall.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i.val) (by simp only [localScore,dif_pos i.property,if_neg hi])).symm
  let retained := graphCopyClearMarginal keep proj mass z
  let omitted := ∏ i : {i // ¬ keep i}, ∑ x : X i.val, mass i.val x
  have hRetained : 0 ≤ retained := Finset.prod_nonneg fun i _ =>
    Finset.sum_nonneg fun x _ => by split <;> first | exact hMass i.val x | exact le_rfl
  have hOmitted : omitted ≤ 1 := by
    unfold omitted
    rw [← Finset.prod_const_one]
    exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun x _ => hMass i.val x) (fun i _ => hNorm i.val)
  calc
    _ ≤ ∑ x, ∏ i, localScore i (x i) := Finset.sum_le_sum fun x _ => (hw x).trans_eq (factor x)
    _ = ∏ i, ∑ x, localScore i x := (Fintype.prod_sum localScore).symm
    _ = retained * omitted := by
      rw [← Fintype.prod_subtype_mul_prod_subtype keep (fun i => ∑ x, localScore i x)]
      apply congrArg₂ (· * ·)
      · exact Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => dif_pos i.property
      · exact Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => dif_neg i.property
    _ ≤ retained := mul_le_of_le_one_right hRetained hOmitted

end

end QSampVerif
