import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCenteredRead
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighIntegration

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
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
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (fresh : Fresh v lam ambient C)
variable (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P) (blank : QState ambient)

private abbrev geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
private abbrev visible (k : ℕ) (p : Visible v P start k) :=
  originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
private abbrev budget (k : ℕ) (p : Visible v P start k) :=
  R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial (geom R B hJobs hRoster fresh hFresh) blank k p
private abbrev rate : ℝ := (Fintype.card Pick : ℝ)⁻¹
private abbrev δ (v : ℕ) : ℝ := (2/3 : ℝ)^(3^v)

/-- Center the common original forest read on its physical reference.
The stopped mass is controlled at every literal node. The terminal
law uses the same reference at the completed original target cut. -/
theorem originalCCZForestCommonAccepted_centered {O : Type*} [Fintype O]
    (M : ℕ) (h : ℝ) (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hRetired : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i))
    (hBlank : SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn (geom R B hJobs hRoster fresh hFresh)
      (R.originalCCZForestSlots lam C 0 initial.member))) blank)
    (stopped : (k : ℕ) → Visible v P start k → O → ℝ)
    (terminal : Visible v P start R.nodes → O → ℝ)
    (hStoppedPos : ∀ k < R.nodes, ∀ p o, 0 ≤ stopped k p o)
    (hStopped : ∀ k < R.nodes, ∀ p, (∑ o, stopped k p o) ≤
      if start+k*Rounds+154 ≤ P.steps.length then
        rate^k * (δ v * R.originalCCZForestVisibleBudget P (geom R B hJobs hRoster fresh hFresh) k
          (R.visible split tracks start gates reports cap leaf initial k p) blank)
      else 0)
    (hTerminal : ∀ (p : Visible v P start R.nodes), ∃ q : ℝ, 0 ≤ q ∧ ∃ high : O → ℝ,
      (∀ o, 0 ≤ high o ∧ terminal p o = q * target o + high o) ∧
      (∑ o, high o) ≤ if R.nodes = 0 ∨ start+R.nodes*Rounds ≤ P.steps.length then
        rate^R.nodes * (δ v * R.originalCCZForestVisibleBudget P (geom R B hJobs hRoster fresh hFresh) R.nodes
          (R.visible split tracks start gates reports cap leaf initial R.nodes p) blank)
      else 0)
    (hChecks : R.nodes+1 ≤ M) (Y : O → ℂ)
    (hRead : ∀ o, Y o = ((∑ k ∈ Finset.range R.nodes, ∑ p, stopped k p o) + (∑ p, terminal p o) : ℝ)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤
      2 * nativeFactorizableError 0 M (3^v) h *
        R.originalCCZForestVisibleBudget P (geom R B hJobs hRoster fresh hFresh) 0 initial blank := by
  let charge := budget R B hJobs hRoster fresh hFresh split tracks start gates reports cap leaf initial blank
  have hStep := R.originalCCZForestHighPrefixBudget_step split tracks start gates reports cap leaf initial blank
    B hJobs hRoster fresh hFresh hRetired hBlank
  have hPos := R.originalCCZForestHighPrefixBudget_nonneg split tracks start gates reports cap leaf initial
    (geom R B hJobs hRoster fresh hFresh) blank
  have hFirst (k : ℕ) (hk : k < R.nodes) (p : Visible v P start k) :
      (∑ o, stopped k p o) ≤ δ v * charge k p := by
    have hb := hStopped k hk p
    by_cases hLen : start+k*Rounds+154 ≤ P.steps.length
    · have hCut : k ≤ R.nodes ∧ (k = 0 ∨ start+k*Rounds ≤ P.steps.length) :=
        ⟨hk.le,Or.inr ((Nat.le_add_right _ _).trans hLen)⟩
      simp only [if_pos hLen] at hb
      simpa only [charge,budget,originalCCZForestHighPrefixBudget,if_pos hCut,visible,← mul_assoc,mul_comm (δ v)] using hb
    · exact (hb.trans_eq (if_neg hLen)).trans (mul_nonneg (by positivity) (hPos k p))
  have hLast (p : Visible v P start R.nodes) : ∃ q : ℝ, 0 ≤ q ∧ ∃ high : O → ℝ,
      (∀ o, 0 ≤ high o ∧ terminal p o = q * target o + high o) ∧
      (∑ o, high o) ≤ δ v * charge R.nodes p := by
    obtain ⟨q,hq,high,hLaw,hMass⟩ := hTerminal p
    refine ⟨q,hq,high,hLaw,?_⟩
    by_cases hLen : R.nodes = 0 ∨ start+R.nodes*Rounds ≤ P.steps.length
    · have hCut : R.nodes ≤ R.nodes ∧ (R.nodes = 0 ∨ start+R.nodes*Rounds ≤ P.steps.length) := ⟨le_rfl,hLen⟩
      simp only [if_pos hLen] at hMass
      simpa only [charge,budget,originalCCZForestHighPrefixBudget,if_pos hCut,visible,← mul_assoc,mul_comm (δ v)] using hMass
    · exact (hMass.trans_eq (if_neg hLen)).trans (mul_nonneg (by positivity) (hPos R.nodes p))
  have hCentered := originalCCZForestAccepted_centered R.nodes (3^v) M h target hTarget hNorm charge stopped terminal
    hStep hStoppedPos hFirst hLast hChecks (hPos 0 ()) Y hRead
  simpa only [charge,budget,originalCCZForestHighPrefixBudget,Nat.zero_le,eq_self,true_or,true_and,if_true,pow_zero,one_mul,
    originalCCZForestVisibleState] using hCentered

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
