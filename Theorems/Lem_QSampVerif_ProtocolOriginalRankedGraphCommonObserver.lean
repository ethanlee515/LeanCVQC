import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourRecordedFamily
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedRoster

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval NativeLabel Distillation MBQCPadWord
open RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput compiledTargetCircuit NativeFixedTranscript.Path

/-- The shared source clock of an actual admitted roster still has the
complete selected-pad continuation of that roster. -/
theorem protocolNativeOriginalGraph_fourPadFamily_onCommonRecord
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Str)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (priorLog : RSPAttemptLog) :
    let x := commonInput lam C
    let first := (offset x).length
    let plans := protocolRosterPlansFromTape lam C first reference
    let hCols := protocolRosterPlansFromTape_columns_pos lam C first reference
    let A := OriginalRecordedSelectedRows lam C
    let O := Qubits (compiledTargetCircuit lam C).outW.length
    let selected := protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C reference
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let decode s : Option O := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    let Seed := (Fin (mbqcPlanVertices plans) → Key) × Qubits (mbqcPlanVertices plans)
    let stop := 2*N
    let edge := mbqcPlanEdgeRounds plans
    let terminal := (mbqcOriginalTerminalSizes plans).sum
    let Read := (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)
    p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans →
    N = rspAttemptCount p.calibration p.modes.length p.defect →
    ∀ (w : Seed → Str × Transcript) (log : Seed → RSPAttemptLog)
      (observe : Outcome P.steps[stop]? → Path P (stop+1) edge → Path P (stop+1+edge) terminal → Read),
    (∀ s, ProtocolSourceLogRealized S p (V.msgBound x) ((w s).1.drop bits) (log s) (w s) ∧
      (w s).1.drop first = reference.drop first ∧
      protocolRosterPlansFromTape lam C first (w s).1 = plans ∧
      originalRSPGraphSeed plans (log s) (w s).1 bits = s ∧ p.modes.length ≤ (log s).retained.length ∧
      rspAttemptChecks p.calibration p.defect p.modes.length (log s) = true ∧
      rspVerifierTagMessage p.side (log s) = rspVerifierTagMessage p.side priorLog ∧
      ∀ raw, rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw) →
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop p.side decode
      plans hCols w priorLog selected observe →
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V P lam C stop p.side decode
      plans hCols w priorLog selected observe →
    ∀ (a : Outcome P.steps[stop]?) (e : Path P (stop+1) edge) (t : Path P (stop+1+edge) terminal),
      (∀ table : A → ZMod 2 × ZMod 2, observe a e t table = 0) ∨
      ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference
        (observe a e t) := by
  intro x first plans hCols A O selected bits decode Seed stop edge terminal Read hp hN
  subst N
  subst p
  intro w log observe hSource hObserve hRepresents a e t
  let roster := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C reference
  refine protocolNativeOriginalGraph_fourPadFamily_onRecord hFront hAuth hLayout hCap hFrontCap hContext hNext
    (Ref := Ref) P lam C reference priorLog roster w log hCols a e t observe ?_ hObserve hRepresents
  intro s
  obtain ⟨hReal,hTail,_,hSeed,hKeep,hPass,_,hTag⟩ := hSource s
  exact ⟨hReal,hTail,hSeed,hKeep,hPass,hTag⟩

end

end QSampVerif.HNTest.NativeMeasurement
