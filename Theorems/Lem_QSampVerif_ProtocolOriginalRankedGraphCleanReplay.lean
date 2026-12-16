import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedObserver
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedGatedProduct
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPolarizedProducts

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13500
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open FourRosterReplay HonestSourceEval RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup preparationRosterPlans mbqcOriginalRosterCuts

private abbrev Copies (p : List MBQCCopyPlan) := Fin p.length
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Copies p, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Selected (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ
private abbrev Pad (v d : ℕ) (jobs : List PreparationTreeKind) := Selected v d jobs → ZMod 2 × ZMod 2
private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Src (P : Prover) (r : ℕ) [NeZero r] (S : Type*) :=
  Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ
private abbrev V (lam : ℕ) (C : TargetCircuit) := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
private abbrev D (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)

def ProtocolOriginalRankedGraphCleanReplaySpec
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (tape : Str)
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {p : List MBQCCopyPlan}
    {r m cap start : ℕ} [NeZero r] (_hv : 1 ≤ V lam C) : Prop :=
  let v := V lam C
  let d := D lam C
  let jobs := protocolPreparationJobs lam C
  let first := (offset (commonInput lam C)).length
  let π := protocolPrivatePermutation lam C first tape
  let plans := protocolRosterPlansFromTape lam C first tape
  let R := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C tape
  ∀ (geom : p.map MBQCCopyPlan.dimensions = (plans).map MBQCCopyPlan.dimensions)
    (hm : m = mbqcPlanVertices (plans)) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : Ref r m S → ℂ),
    let Letters := OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial
    ∀ (L K : Letters → Src P r S) (ν ω : Letters)
      (raw : MBQCOriginalRankedGraphRecord P plans (Ref r m S) cap start)
      (columns : ∀ i : Copies plans, 0 < plans[i].shape.columns) (leftFrame rightFrame : ℕ → Bool),
    let left := originalGraphSourceCommonSide plans hm fit marks equatorial H conjugate pauli count bound η L ν
    let right := originalGraphSourceCommonSide plans hm fit marks equatorial H conjugate pauli count bound η K ω
    let copies := mbqcOriginalRosterGeometryCopies geom
    let support := mbqcTouchedCopies p marks
    ∀ (phase : support → Fin 4) (dec : MBQCOriginalDecodedWords raw.width 0 raw.count)
      (hd : mbqcOriginalDecodedWordsPass raw.width raw.accepts 0 raw.count dec),
    let accepted := (mbqcOriginalStrictRecordEquiv raw.width raw.accepts 0 raw.count).symm ⟨dec,hd⟩
    raw.pairedClearPass columns left right leftFrame rightFrame η accepted →
    let u := copywisePolarizedVector support
      (fun i => raw.copyVector columns leftFrame left (copies i))
      (fun i => raw.copyVector columns rightFrame right (copies i)) phase
    ∀ (discarded : Drop R.originalRosterTerminalByLeaf → Bool) (a : PreparationRosterLeaf d jobs),
      a ∉ R.originalRosterGraphRecordBad marks raw.pauli →
      ∃ c : ℂ, (R.originalRosterGraphGatedSliceProduct raw copies u dec discarded).1 a.1 a.2 =
        c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π

/-- Use the packed clean-column lemma directly on the verifier's tape chart. -/
theorem protocolOriginalRankedGraphCleanReplay
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (tape : Str)
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {p : List MBQCCopyPlan}
    {r m cap start : ℕ} [NeZero r] (hv : 1 ≤ V lam C) :
    ProtocolOriginalRankedGraphCleanReplaySpec hLayout family b suffix lam C tape
      (P := P) (S := S) (p := p) (r := r) (m := m) (cap := cap) (start := start) hv := by
  delta ProtocolOriginalRankedGraphCleanReplaySpec
  intro v d jobs first π plans R geom hm fit marks equatorial H conjugate pauli count bound η
    Letters L K ν ω raw columns leftFrame rightFrame left right copies support phase dec hd accepted hPass u discarded a hClean
  exact R.originalRosterGraphPackedGatedSlice_clean hv geom hm fit marks equatorial H conjugate pauli count bound η
    L K ν ω raw columns leftFrame rightFrame phase dec hd hPass discarded a hClean

end

end QSampVerif.HNTest.NativeMeasurement
