import Theorems.Lem_QSampVerif_ProtocolTargetOriginalDependentForestCentered

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option cleanup.letToHave false

namespace QSampVerif

open TriorthogonalCCZ
open scoped Classical

noncomputable section

/-- The original stopped CCZ mass and the exact terminal target law
are charged against the single incoming visible physical reference.
The terminal contribution may already have been averaged over a hidden
order history and the remaining original target keys. -/
theorem originalCCZForestAccepted_centered {A : ℕ → Type} [∀ k, Fintype (A k)] {O : Type*} [Fintype O]
    (steps distance M : ℕ) (h : ℝ) (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (budget : (k : ℕ) → OriginalCCZVisiblePrefix A k → ℝ)
    (stopped : (k : ℕ) → OriginalCCZVisiblePrefix A k → O → ℝ)
    (terminal : OriginalCCZVisiblePrefix A steps → O → ℝ)
    (hStep : ∀ k (p : OriginalCCZVisiblePrefix A k), (∑ a, budget (k+1) (p,a)) ≤ budget k p)
    (hHighPos : ∀ k < steps, ∀ p o, 0 ≤ stopped k p o)
    (hHigh : ∀ k < steps, ∀ p, (∑ o, stopped k p o) ≤ (2/3 : ℝ)^distance * budget k p)
    (hTerminal : ∀ p, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : O → ℝ,
      (∀ o, 0 ≤ high o ∧ terminal p o = q * target o + high o) ∧
      (∑ o, high o) ≤ (2/3 : ℝ)^distance * budget steps p)
    (hChecks : steps+1 ≤ M) (hBudget : 0 ≤ budget 0 ()) (Y : O → ℂ)
    (hRead : ∀ o, Y o = ((∑ k ∈ Finset.range steps, ∑ p, stopped k p o) + (∑ p, terminal p o) : ℝ)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤
      2 * nativeFactorizableError 0 M distance h * budget 0 () := by
  choose q hq residual hLaw hResidual using hTerminal
  let first (o : O) := ∑ k ∈ Finset.range steps, ∑ p, stopped k p o
  let final (o : O) := ∑ p, residual p o
  let mass := ∑ p, q p
  have hFirst (o : O) : 0 ≤ first o := Finset.sum_nonneg fun k hk =>
    Finset.sum_nonneg fun p _ => hHighPos k (Finset.mem_range.mp hk) p o
  have hFinal (o : O) : 0 ≤ final o := Finset.sum_nonneg fun p _ => (hLaw p o).1
  have hFirstSum := originalCCZDependentAcceptedHigh_le steps distance budget stopped hStep hHigh
  have hFinalSum : (∑ o, final o) ≤ (2/3 : ℝ)^distance * budget 0 () := by
    unfold final
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ p, (2/3 : ℝ)^distance * budget steps p := Finset.sum_le_sum fun p _ => hResidual p
      _ = (2/3 : ℝ)^distance * ∑ p, budget steps p := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (originalCCZDependent_budget_le budget hStep steps) (by positivity)
  have hTotal (o : O) : Y o = ((mass * target o + (first o + final o) : ℝ) : ℂ) := by
    rw [hRead]
    apply congrArg Complex.ofReal
    change first o + (∑ p, terminal p o) = _
    simp only [(hLaw _ o).2,Finset.sum_add_distrib,← Finset.sum_mul,mass,final]
    ring
  rw [funext hTotal]
  refine (centeredAccepted_le_bad_mass target (fun o => first o + final o) mass hTarget hNorm
    (fun o => add_nonneg (hFirst o) (hFinal o))).trans ?_
  simp only [Finset.sum_add_distrib]
  calc
    _ ≤ 2 * ((steps : ℝ) * (2/3 : ℝ)^distance * budget 0 () + (2/3 : ℝ)^distance * budget 0 ()) := by
      gcongr
    _ = 2 * ((steps : ℝ)+1) * (2/3 : ℝ)^distance * budget 0 () := by ring
    _ ≤ _ := by
      simp only [nativeFactorizableError,Nat.cast_zero,mul_zero,zero_mul,zero_add]
      have hs : (steps : ℝ)+1 ≤ M := by exact_mod_cast hChecks
      calc
        _ ≤ 2*(M : ℝ)*(2/3 : ℝ)^distance * budget 0 () := by gcongr
        _ = _ := by ring

end

end QSampVerif
