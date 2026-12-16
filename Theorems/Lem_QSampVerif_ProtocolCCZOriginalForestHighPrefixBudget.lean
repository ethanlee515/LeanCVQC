import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleBudget
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalDependentForestCentered

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Roots R → Fin (14^depth) → Bool
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun v depth ambient)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient) (blank : QState ambient)

/-- Each literal forest cut keeps retired factors supported on exactly
its consumed original wires, and its occupied blank factor away from the live wires. -/
theorem originalCCZForestVisibleState_supported
    (hRetired : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i))
    (hBlank : SupportedAwayFrom
      (Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 initial.member))) blank)
    (k : ℕ) (hk : k ≤ R.nodes) (p : Visible v P start k) :
    let state := originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
    (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i)
      (R.originalCCZTreePrefix k i) (state.retired i)) ∧
    SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k state.member))) blank := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact ⟨hRetired,hBlank⟩
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    have ht : k < R.nodes := hk
    obtain ⟨hRet,hB⟩ := ih ht.le p
    let state := originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
    simp only [originalCCZForestVisibleState,dif_pos ht]
    refine ⟨originalCCZForestVisibleStep_retired split tracks start gates reports cap leaf k ht state a hRet,?_⟩
    apply hB.of_subset
    apply R.originalCCZForestPlaceOn_mono geom
    simpa only [dif_pos ht] using originalCCZForestVisibleStep_live_subset (lam := lam) (C := C)
      split tracks start gates reports cap leaf k ht state a

/-- The original visible reference multiplied by the uniform cost of
its consumed private control orders. Once a node clock is unavailable,
there is no genuine continuation budget beyond that clock. -/
def originalCCZForestHighPrefixBudget (k : ℕ) (p : Visible v P start k) : ℝ :=
  if k ≤ R.nodes ∧ (k = 0 ∨ start+k*Rounds ≤ P.steps.length) then
    ((Fintype.card Pick : ℝ)⁻¹)^k * R.originalCCZForestVisibleBudget P geom k
      (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p) blank
  else 0

/-- Reference masses stay nonnegative on the original physical cut. -/
theorem originalCCZForestVisibleBudget_nonneg (k : ℕ) (state : R.OriginalCCZForestVisibleState P) :
    0 ≤ R.originalCCZForestVisibleBudget P geom k state blank := by
  unfold originalCCZForestVisibleBudget originalCCZForestReference
  apply (Complex.nonneg_iff.mp ?_).1
  apply Matrix.PosSemidef.trace_nonneg
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.submatrix
  exact liveReference_pos _ (Matrix.posSemidef_vecMulVec_self_star _)

theorem originalCCZForestHighPrefixBudget_nonneg (k : ℕ) (p : Visible v P start k) :
    0 ≤ R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial geom blank k p := by
  unfold originalCCZForestHighPrefixBudget
  split
  · exact mul_nonneg (by positivity) (R.originalCCZForestVisibleBudget_nonneg geom blank k _)
  · exact le_rfl

variable (B : TargetAcceptedLayout v depth ambient lam C) (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hRoster : B.roster = R.roster) (fresh : Fresh v lam ambient C)
variable (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))

private abbrev chart := R.originalCCZForestPlace B hJobs hRoster fresh hFresh

/-- The original chronological visible prefixes share one incoming
reference budget, with missing final Bell replies stopping the budget. -/
theorem originalCCZForestHighPrefixBudget_step
    (hRetired : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i))
    (hBlank : SupportedAwayFrom
      (Set.range (R.originalCCZForestPlaceOn (chart R B hJobs hRoster fresh hFresh)
        (R.originalCCZForestSlots lam C 0 initial.member))) blank)
    (k : ℕ) (p : Visible v P start k) :
    let budget := R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial
      (chart R B hJobs hRoster fresh hFresh) blank
    (∑ a : OriginalCCZVisibleCell v P start k, budget (k+1) (p,a)) ≤ budget k p := by
  intro budget
  let geom := chart R B hJobs hRoster fresh hFresh
  by_cases hNext : k+1 ≤ R.nodes ∧ start+(k+1)*Rounds ≤ P.steps.length
  · have hk : k < R.nodes := hNext.1
    have hLen : start+k*Rounds+154 ≤ P.steps.length := by
      rw [Nat.add_mul,one_mul,← Nat.add_assoc] at hNext
      exact hNext.2
    have hNow : k ≤ R.nodes ∧ (k = 0 ∨ start+k*Rounds ≤ P.steps.length) :=
      ⟨hk.le,Or.inr ((Nat.le_add_right _ _).trans hLen)⟩
    have hNext' : k+1 ≤ R.nodes ∧ (k+1 = 0 ∨ start+(k+1)*Rounds ≤ P.steps.length) :=
      ⟨hNext.1,Or.inr hNext.2⟩
    have ⟨hRet,hB⟩ := R.originalCCZForestVisibleState_supported split tracks start gates reports cap leaf initial geom blank
      hRetired hBlank k hk.le p
    have hMean := R.originalCCZForestVisibleBudget_orderMean P B hJobs hRoster fresh hFresh
      split tracks start gates reports cap leaf k hk
      (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p) blank hRet hB hLen
    simp only [budget,originalCCZForestHighPrefixBudget,if_pos hNow,if_pos hNext',
      originalCCZForestVisibleState,dif_pos hk,← Finset.mul_sum,pow_succ,mul_assoc,chart,hMean,le_refl]
  · have hNext' : ¬(k+1 ≤ R.nodes ∧ (k+1 = 0 ∨ start+(k+1)*Rounds ≤ P.steps.length)) := by
      simpa only [Nat.succ_ne_zero,false_or] using hNext
    simp only [budget,originalCCZForestHighPrefixBudget,if_neg hNext',Finset.sum_const_zero]
    exact R.originalCCZForestHighPrefixBudget_nonneg split tracks start gates reports cap leaf initial geom blank k p

/-- The first-high charges at all original reply clocks are drawn from
one starting physical reference. Each local charge already includes
its current order average. -/
theorem originalCCZForestHighPrefixAccepted_le {O : Type*} [Fintype O]
    (hRetired : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i))
    (hBlank : SupportedAwayFrom
      (Set.range (R.originalCCZForestPlaceOn (chart R B hJobs hRoster fresh hFresh)
        (R.originalCCZForestSlots lam C 0 initial.member))) blank)
    (high : (k : ℕ) → Visible v P start k → O → ℝ)
    (hHigh : ∀ k < R.nodes, ∀ p, (∑ z, high k p z) ≤ (2/3 : ℝ)^(3^v) *
      R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial (chart R B hJobs hRoster fresh hFresh) blank k p) :
    (∑ z, ∑ k ∈ Finset.range R.nodes, ∑ p, high k p z) ≤
      (R.nodes : ℝ)*(2/3 : ℝ)^(3^v) *
        R.originalCCZForestVisibleBudget P (chart R B hJobs hRoster fresh hFresh) 0 initial blank := by
  let budget := R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial (chart R B hJobs hRoster fresh hFresh) blank
  have hBound := originalCCZDependentAcceptedHigh_le R.nodes (3^v) budget high
    (R.originalCCZForestHighPrefixBudget_step split tracks start gates reports cap leaf initial blank
      B hJobs hRoster fresh hFresh hRetired hBlank) hHigh
  simpa only [budget,originalCCZForestHighPrefixBudget,zero_le,eq_self,or_true,true_or,true_and,if_true,pow_zero,one_mul,
    originalCCZForestVisibleState] using hBound

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
