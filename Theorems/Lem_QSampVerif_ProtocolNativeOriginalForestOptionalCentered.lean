import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPhysicalCoupling
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPhysicalCentered

set_option autoImplicit false
set_option maxHeartbeats 220000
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
private abbrev Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Fin 14 → Fin 3 → Bool
private abbrev Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}

private abbrev Factor (orders : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots

variable (anchor : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset)
  (slots := slots) orders)

private abbrev run := anchor.boundary.run

variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Roots (run anchor) → Fin (14^D lam C) → Bool)
variable (fallback : RegisterBasis (V lam C) 3 → ℂ)
variable (H : Code (V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear (run anchor))
variable (A : Code (V lam C) → Type) [∀ π, Fintype (A π)]

private abbrev Key := Control (run anchor) × Target lam C

variable (label : ∀ π, Key anchor → A π → H π)
variable (row : OriginalForestOptionalPhysicalStarts anchor other H base A label)
variable (budget : ∀ π, H π → ℝ) (mass : ∀ π, Key anchor → A π → ℝ)

/-- The centered forest bound for the actual optional graph rows when
their weights fit the common coarse CCZ column envelope. -/
def OriginalForestOptionalCenteredSpec (M : ℕ) (h : ℝ) : Prop :=
  Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length →
  0 < (targetReadRounds lam C).length →
  (∀ π, (∀ b, 0 ≤ budget π b) ∧ ∑ b, budget π b ≤ 1) →
  (∀ π i b, 0 ≤ mass π i b) →
  (∀ π i b f, row π i b = some f → 0 ≤ f.factor.weight ∧ f.factor.weight ≤ mass π i b) →
  (∀ π i h, (∑ b, if label π i b = h then mass π i b else 0) ≤ budget π h) →
  (∀ π b, ((run anchor).withSecrets π (run anchor).orders (run anchor).orderLength).OriginalCCZForestClearInvariant leaf 0 (base π b)) →
  nativePlainMass fallback = 1 →
  (∀ j : Roots (run anchor), (Finset.univ.filter (fun l => leaf j l = true)).card < 2^D lam C) →
  (Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C)))) →
  (run anchor).nodes+1 ≤ M →
  acceptedL1 (centerAccepted (fun o => ((compiledTargetCircuit lam C).outputDist o : ℂ))
    (originalForestOptionalPhysicalRead anchor other H base A label row spec.depth)) ≤
    2 * nativeFactorizableError 0 M (3^V lam C) h * refMass (anchor.startReference spec.depth) anchor.outer

/-- Charge the actual fine graph row output against the common visible
Four reference after coupling the row weights across private orders. -/
theorem originalForestOptionalPhysicalRead_centered (M : ℕ) (h : ℝ) :
    OriginalForestOptionalCenteredSpec anchor other spec leaf fallback H base A label row budget mass M h := by
  delta OriginalForestOptionalCenteredSpec
  intro hFinal hNonempty hBudget hMass hWeight hSum hBase hFallback hLow aux hCount
  obtain ⟨joint,selected,hPos,hTotal,hRead⟩ := originalForestOptionalPhysicalRead_couple anchor other H base A label row budget mass
    spec.depth (fun π => (hBudget π).1) hMass hWeight hSum
  have hJoint π : (∀ x, 0 ≤ joint π x) ∧ ∑ x, joint π x ≤ 1 :=
    ⟨hPos π,(hTotal π).trans_le (hBudget π).2⟩
  have hBound := originalForestCoupledPhysicalRead_centered anchor other spec leaf fallback _ _ joint selected M h
    hFinal hNonempty hJoint (fun π x => hBase π x.1) hFallback hLow aux hCount
  exact (congrArg (fun Y => acceptedL1 (centerAccepted (fun o => ((compiledTargetCircuit lam C).outputDist o : ℂ)) Y)) hRead).trans_le hBound

end

end QSampVerif.HNTest.NativeMeasurement
