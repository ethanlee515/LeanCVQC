import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStopped

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Pick
private abbrev Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev Prefix (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (V lam C) P (start beforeCCZ lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
variable (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C)
variable (hRoster : B.roster = R.roster)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

variable (slots : Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (fallback : RegisterBasis (V lam C) 3 → ℂ)
variable (H : Code (V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear R) (weight : ∀ π, H π → ℝ)
variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other B.place slots initial H)
variable (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))

private abbrev g (lam : ℕ) (C : TargetCircuit) := protocolFourGateSlots lam C
private abbrev r (lam : ℕ) (C : TargetCircuit) := protocolFourReportSlots lam C
private abbrev cap (Vfy : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := Vfy.msgBound (commonInput lam C)
private abbrev geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
private abbrev visible (k : ℕ) (p : Prefix beforeCCZ lam C P k) :=
  R.originalCCZForestVisibleState split tracks (start beforeCCZ lam C) (g lam C) (r lam C) (cap Vfy lam C) leaf initial k p
private abbrev codeRun (π : Code (V lam C)) := R.withSecrets π R.orders R.orderLength
/-- A coupled family of genuine original startup reads incurs the
physical forest error against its common incoming reference. -/
def OriginalForestCoupledCenteredSpec (M : ℕ) (h : ℝ) : Prop :=
  let st := start beforeCCZ lam C
  let chart := geom R B hRoster hJobs fresh hFresh
  let target := (compiledTargetCircuit lam C).outputDist
  let terminal := originalForestCoupledTerminal R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family
  initial.prior.length = st →
  st + R.horizon = prior.rounds (commonInput lam C) →
  (∀ π, (∀ h, 0 ≤ weight π h) ∧ ∑ h, weight π h ≤ 1) →
  (∀ π h, (codeRun R π).OriginalCCZForestClearInvariant leaf 0 (base π h)) →
  nativePlainMass fallback = 1 →
  (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
    (R.originalCCZTreePrefix 0 i) (initial.retired i)) →
  (∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
  SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn chart
    (R.originalCCZForestSlots lam C 0 initial.member))) blank →
  (∀ p : Prefix beforeCCZ lam C P R.nodes, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Output lam C → ℝ,
    (∀ o, 0 ≤ high o ∧ terminal p o = q * target o + high o) ∧
    (∑ o, high o) ≤ if R.nodes = 0 ∨ st+R.nodes*cczDistillationNodeRounds ≤ P.steps.length then
      ((Fintype.card Pick : ℝ)⁻¹)^R.nodes *
        ((2/3 : ℝ)^(3^V lam C) * R.originalCCZForestVisibleBudget P chart R.nodes (visible (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial R.nodes p) blank)
    else 0) →
  R.nodes+1 ≤ M →
  acceptedL1 (centerAccepted (fun o => (target o : ℂ))
    (originalForestCoupledRead R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family)) ≤
    2 * nativeFactorizableError 0 M (3^V lam C) h * R.originalCCZForestVisibleBudget P chart 0 initial blank

/-- Center the exact coupled original read, charging every stopped
branch and the genuine terminal read to the same physical reference. -/
theorem originalForestCoupledRead_centered (M : ℕ) (h : ℝ) :
    OriginalForestCoupledCenteredSpec R B hRoster hJobs hLength other slots spec leaf initial fresh blank fallback H base weight family hFresh M h := by
  delta OriginalForestCoupledCenteredSpec
  intro st chart target terminal hStart hClock hWeight hBase hFallback hRet hBlank hBlankCut hTerminal hChecks
  let Y := originalForestCoupledRead R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family
  let stopped := originalForestCoupledStopped R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family
  have hHigh := originalForestCoupledStopped_bound R B hRoster hJobs hLength other slots spec leaf initial fresh blank fallback H base weight family hFresh
    hWeight hBase hFallback hRet hBlank hBlankCut
  have hFreshRoots (i : Roots R) : Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place) := by
    have hPlace := (R.originalCCZReplayBlock B hJobs i).place_eq_of_roster (R.rootAt i).layout
      ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt i).jobsEq)).trans (hRoster.trans (R.rootAt i).rosterEq.symm))
    rw [← hPlace]
    exact hFresh i
  have hRead (o : Output lam C) := originalForestCoupledRead_decompose R hJobs hLength other B.place slots spec leaf initial fresh blank fallback
    H base weight family hStart hClock hBase hFallback hFreshRoots hBlank hRet o
  exact R.originalCCZForestCommonAccepted_centered B hJobs hRoster fresh hFresh split tracks st (g lam C) (r lam C) (cap Vfy lam C)
    leaf initial blank M h target (compiledTargetCircuit lam C).outputDist_nonneg (compiledTargetCircuit lam C).sum_outputDist
    hRet hBlankCut stopped terminal (fun k hk p => (hHigh k hk p).1) (fun k hk p => (hHigh k hk p).2) hTerminal hChecks Y hRead

end

end QSampVerif.HNTest.NativeMeasurement
