import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHiddenState

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Roots R → Fin (14^depth) → Bool
private abbrev Clear {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :=
  Roots R → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient : ℕ} {R : NativeCCZRun v depth ambient} {P : Prover}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)

/-- The startup refinement that supplies the actual prepared family
and original normalized clear column on an entire hidden trajectory. -/
def originalCCZForestHiddenInitial (H : Type) :
    (k : ℕ) → (p : Visible v P start k) →
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p → H
  | 0, (), h => h
  | k+1, (p,_), h => originalCCZForestHiddenInitial H k p h.1

/-- Nonnegative conditional plaintext refinements propagate the common
startup weight bound on each strict hidden trajectory. -/
theorem originalCCZForestHiddenWeight_mono (H : Type) [Fintype H] (base : H → Clear R)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h))
    (actual envelope : H → ℝ) (hDom : ∀ h, actual h ≤ envelope h)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (k : ℕ) (p : Visible v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base actual fallback k p h ≤
      originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base envelope fallback k p h := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact hDom h
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · simp only [originalCCZForestHiddenWeight,dif_pos hk]
      exact mul_le_mul_of_nonneg_right (ih p h.1)
        ((originalCCZForestHiddenLowWeight_subprobability split tracks start gates reports cap leaf initial
          H base hBase fallback hFallback k hk p a h.1).1 _)
    · simp only [originalCCZForestHiddenWeight,dif_neg hk,le_refl]

/-- Every strict hidden trajectory at a later prefix has zero weight
when the prover did not supply the last original node's Bell reply. -/
theorem originalCCZForestHiddenWeight_eq_zero_of_short (H : Type) (base : H → Clear R)
    (weight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ)
    (k : ℕ) (p : Visible v P start (k+1))
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) p)
    (hShort : P.steps.length < start+(k+1)*cczDistillationNodeRounds) :
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback (k+1) p h = 0 := by
  obtain ⟨p,a⟩ := p
  by_cases hk : k < R.nodes
  · simp only [originalCCZForestHiddenWeight,dif_pos hk]
    apply mul_eq_zero_of_right
    unfold originalCCZForestHiddenLowWeight
    dsimp only
    refine if_neg fun hValid => (Nat.not_le_of_gt hShort) ?_
    have hWidth := hValid.1
    unfold originalCCZForestVisibleFields at hWidth
    have hLen := originalCCZForestVisibleWidth_length v P _ (start+k*cczDistillationNodeRounds) cap a.1 _ hWidth
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact hLen
  · simp only [originalCCZForestHiddenWeight,dif_neg hk]

theorem originalCCZForestHiddenWeight_eq_zero_of_unavailable (H : Type) (base : H → Clear R)
    (weight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ) (k : ℕ) (p : Visible v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (hEmpty : ¬(k = 0 ∨ start+k*cczDistillationNodeRounds ≤ P.steps.length)) :
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback k p h = 0 := by
  cases k with
  | zero => exact (hEmpty (Or.inl rfl)).elim
  | succ k =>
    exact originalCCZForestHiddenWeight_eq_zero_of_short split tracks start gates reports cap leaf initial H base weight fallback
      k p h (Nat.lt_of_not_ge fun hm => hEmpty (Or.inr hm))

/-- The strict decoded trajectory fixes the consumed order prefix as a
single function on its actual chronological positions. -/
theorem originalCCZForestHiddenCompatible_iff (H : Type) (orders : ℕ → Order)
    (k : ℕ) (p : Visible v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    let recovered (i : Fin k) := (originalNodeSelectedOrderEquiv
      (originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p h i)).symm
        (originalCCZForestDisclosedOrders start k p i)
    originalCCZForestHiddenCompatible split tracks start gates reports cap leaf initial H orders k p h ↔
      (fun i : Fin k => orders i.val) = recovered := by
  intro recovered
  exact ⟨fun h => funext h,fun h i => congrFun h i⟩

/-- The terminal order average retains each hidden history's inherited
weight at its own recovered original control tape. -/
theorem originalCCZForestTerminalControl_mean {H : Type*} [Fintype H] (k : ℕ)
    (recovered : H → (Fin k → Order)) (weight read : (Fin k → Order) → H → ℝ) :
    (Fintype.card (Fin k → Order) : ℝ)⁻¹ * (∑ o : Fin k → Order, ∑ h : H,
      if o = recovered h then weight o h * read o h else 0) =
      ((Fintype.card Order : ℝ)⁻¹)^k * ∑ h : H, weight (recovered h) h * read (recovered h) h := by
  rw [Finset.sum_comm]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun h _ => ?_)
  rw [Finset.sum_eq_single (recovered h)]
  · rw [if_pos rfl]
  · intro o _ ho
    exact if_neg ho
  · simp

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
