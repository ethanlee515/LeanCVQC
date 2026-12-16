import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStarts
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledTarget

set_option autoImplicit false
set_option maxHeartbeats 600000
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
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}
variable (anchor : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) lam C P bank retained offset orders slots)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
private abbrev run := anchor.boundary.run
variable (leaf : Roots (run anchor) → Fin (14^D lam C) → Bool)
variable (fallback : RegisterBasis (V lam C) 3 → ℂ)
variable (H : Code (V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear (run anchor)) (weight : ∀ π, H π → ℝ)
variable (rowAt : OriginalForestCoupledPhysicalStarts anchor other H base)

/-- The original verified forest bound on a common visible table of
optional physical Four starts with a subprobability of startup labels. -/
def OriginalForestPhysicalCenteredSpec (M : ℕ) (h : ℝ) : Prop :=
  let R := run anchor
  Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length →
  0 < (targetReadRounds lam C).length →
  (∀ π, (∀ b, 0 ≤ weight π b) ∧ ∑ b, weight π b ≤ 1) →
  (∀ π b, (R.withSecrets π R.orders R.orderLength).OriginalCCZForestClearInvariant leaf 0 (base π b)) →
  nativePlainMass fallback = 1 →
  (∀ j : Roots R, (Finset.univ.filter (fun l => leaf j l = true)).card < 2^D lam C) →
  (Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C)))) →
  R.nodes+1 ≤ M →
  acceptedL1 (centerAccepted (fun o => ((compiledTargetCircuit lam C).outputDist o : ℂ))
    (originalForestCoupledPhysicalRead anchor other H base weight rowAt spec.depth)) ≤
    2 * nativeFactorizableError 0 M (3^V lam C) h * refMass (anchor.startReference spec.depth) anchor.outer

/-- Center the original optional startup read on exactly the
decorated Four input reference of the common visible geometry. -/
theorem originalForestCoupledPhysicalRead_centered (M : ℕ) (h : ℝ) :
    OriginalForestPhysicalCenteredSpec anchor other spec leaf fallback H base weight rowAt M h := by
  delta OriginalForestPhysicalCenteredSpec
  intro R hFinal hNonempty hWeight hBase hFallback hLow aux hCount
  let F := originalForestCoupledPhysicalFamilies anchor other H base rowAt
  let B := anchor.boundary.layout
  have hBound := originalForestCoupledTarget_centered R B anchor.boundary.roster anchor.boundary.jobs
     anchor.rosterLength.symm other slots spec leaf anchor.splitState (anchor.startFresh spec.depth)
     (anchor.startBlank spec.depth) fallback H base weight F anchor.boundary.seed rfl M h
  have hResult := hBound anchor.splitState_length anchor.startClock hFinal hNonempty hWeight hBase hFallback hLow
    anchor.startRetired_supported (anchor.startBlank_supported spec.depth) (anchor.startBlank_supportedOn spec.depth) aux hCount
  rw [originalForestCoupledPhysicalRead_eq anchor other spec leaf fallback H base weight rowAt spec.depth hFinal,
    anchor.startVisibleBudget_eq spec.depth] at hResult
  exact hResult

end

end QSampVerif.HNTest.NativeMeasurement
