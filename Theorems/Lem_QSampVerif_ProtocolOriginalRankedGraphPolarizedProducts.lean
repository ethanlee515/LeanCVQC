import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedPositiveColumns
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCommonCharge
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGeometryTrap

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection TrapCode
open scoped Classical Matrix

noncomputable section

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes

private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Src (P : Prover) (r : ℕ) [NeZero r] (S : Type*) :=
  Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- The actual packed source pair preserves each original real column
outside the literal marked or flipped leaves after the copy transport
and four-phase polarization. -/
theorem originalRosterGraphPackedPolarizedColumns_clean
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {p : List MBQCCopyPlan}
    {r m cap start : ℕ} [NeZero r] (hv : 1 ≤ v)
    (geom : p.map MBQCCopyPlan.dimensions = (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hm : m = mbqcPlanVertices (Plans v d bits π jobs tapes)) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits P.n) (Qubits P.n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : Ref r m S → ℂ) :
    let plans := Plans v d bits π jobs tapes
    let Letters := OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial
    ∀ (L K : Letters → Src P r S) (ν ω : Letters)
      (raw : MBQCOriginalRankedGraphRecord P plans (Ref r m S) cap start)
      (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns) (leftFrame rightFrame : ℕ → Bool),
    let left := originalGraphSourceCommonSide plans hm fit marks equatorial H conjugate pauli count bound η L ν
    let right := originalGraphSourceCommonSide plans hm fit marks equatorial H conjugate pauli count bound η K ω
    let copies := mbqcOriginalRosterGeometryCopies geom
    let support := mbqcTouchedCopies p marks
    ∀ (phase : support → Fin 4) (dec : NativeFramedOutcomes raw.width raw.accepts 0 raw.count),
    raw.pairedClearPass columns left right leftFrame rightFrame η dec →
    let u := copywisePolarizedVector support
      (fun i => raw.copyVector columns leftFrame left (copies i))
      (fun i => raw.copyVector columns rightFrame right (copies i)) phase
    let physical := copies.piCongr (Z := fun i => EuclideanSpace ℂ (raw.RecordedCopyBasis i))
      (fun i => Equiv.refl (EuclideanSpace ℂ (raw.RecordedCopyBasis (copies i)))) u
    let factor (i : Fin plans.length) (x : Fin plans[i].shape.rows → Bool) :=
      (physical i).ofLp (raw.decodedCopies dec i,x)
    ∀ (discarded : Drop R.originalRosterTerminalByLeaf → Bool) (a : PreparationRosterLeaf d jobs),
      a ∉ R.originalRosterGraphRecordBad marks raw.pauli →
      ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
        c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  intro plans Letters L K ν ω raw columns leftFrame rightFrame left right copies support phase dec hPass
  let fitAt : mbqcPlanVertices plans ≤ r*r := hm ▸ fit
  let equator := originalGraphSourceEquator plans fitAt marks equatorial
  let comp := originalGraphSourceComp plans fitAt marks equatorial
  have hEq := mbqcOriginalGraphMarkedEmbedding_mem plans fitAt marks equator (Finset.filter_subset _ _)
  have hCo := mbqcOriginalGraphMarkedEmbedding_mem plans fitAt marks comp (Finset.filter_subset _ _)
  let X (a : Letters) := protocolNativeGraphSourceCommonCipher plans hm fit H conjugate pauli count bound (L a)
  have hSupport (i : Fin p.length) (hi : i ∈ support) : copies i ∈ mbqcTouchedCopies plans marks :=
    (mbqcTouchedCopies_geometry geom marks i).mpr hi
  exact R.originalRosterGraphRecordedPolarizedColumns_clean hv fitAt marks
    (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
    hEq hCo X ν η raw columns leftFrame rightFrame right copies support hSupport phase dec hPass

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
