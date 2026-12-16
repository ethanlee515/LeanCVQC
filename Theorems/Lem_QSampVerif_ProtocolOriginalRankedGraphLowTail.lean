import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceLowCell
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedRoster
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowMarks
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCleanReplay
import Theorems.Lem_QSampVerif_ProtocolNativeFullPositiveReadout
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPadFamily

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection RealCompilerLayout
open FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup preparationRosterPlans mbqcOriginalRosterCuts

private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Src (P : Prover) (r : ℕ) [NeZero r] (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ

/-- The conditional low graph estimate on the actual pristine roster law.
Each Fourier arm has a common source charge and every nonzero observer is
the verifier's actual selected-pad continuation. -/
def ProtocolNativeOriginalGraphLowTailSpec
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset geometry physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase) (lam : ℕ) (C : TargetCircuit) : Prop :=
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let boundary := (offset x).length
  let tape := protocolNativePristineRankedRosterTape lam C boundary
  let plans (r : OriginalRankedGraphCoins lam C) := protocolRosterPlansFromTape lam C boundary (tape r)
  let A := OriginalRecordedSelectedRows lam C
  let O := Qubits (compiledTargetCircuit lam C).outW.length
  let target (o : O) := ((compiledTargetCircuit lam C).outputDist o : ℂ)
  let err := nativeFactorizableError 0 (protocolNativeCheckedBitCap lam C) (3^TargetOriginalCodeLevel lam C) (μ^3 : ℕ)
  ∀ {P : Prover} {Z : Type} [Fintype Z] [DecidableEq Z] {p : List MBQCCopyPlan}
    {cap start r m : ℕ} [NeZero r]
    (master : MBQCOriginalRankedGraphRecord P p (Ref r m Z) cap start) (raw : master.LiteralPhysicalPath)
    (cells : ∀ k : OriginalRankedGraphCoins lam C, OriginalRankedGraphPairCell master A O (plans k))
    (pos : ∀ k, m = mbqcPlanVertices (plans k)) (fit : m ≤ r*r)
    (square : Finset (Fin (r*r))) (_hSquare : square.card ≤ 2*(8*μ)) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits P.n) (Qubits P.n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (η : Ref r m Z → ℂ) (leftFrame rightFrame : ℕ → Bool)
    (L R : ∀ k, OriginalGraphSourceLabels (plans k) (pos k ▸ fit) square equatorial → Src P r Z)
    (ν ω : ∀ k, OriginalGraphSourceLabels (plans k) (pos k ▸ fit) square equatorial)
    (left right : MBQCOriginalRosterCoherentSide P.n p (Ref r m Z) 0),
  (∀ k, (cells k).selected = protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C (tape k)) →
  (∀ k, (cells k).left = originalGraphSourceCommonSide (plans k) (pos k) fit square equatorial H conjugate pauli count bound η (L k) (ν k)) →
  (∀ k, (cells k).right = originalGraphSourceCommonSide (plans k) (pos k) fit square equatorial H conjugate pauli count bound η (R k) (ω k)) →
  (∀ k, mbqcOriginalRosterGeometryCharacters (cells k).geometry 0 left.charge = (cells k).left.charge) →
  (∀ k, mbqcOriginalRosterGeometryCharacters (cells k).geometry 0 right.charge = (cells k).right.charge) →
  (∀ k, (∀ pads, (cells k).guardedObserver raw pads = 0) ∨
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P (tape k)
      ((cells k).guardedObserver raw)) →
  (∀ j : Fin (protocolPreparationJobs lam C).length, originalRankedGraphMasterHigh master lam C j square (μ^3) raw = false) →
  originalRankedGraphPositiveForestBound master raw plans cells leftFrame rightFrame η target err (mbqcTouchedCopies p square)

end

end QSampVerif.HNTest.NativeMeasurement
