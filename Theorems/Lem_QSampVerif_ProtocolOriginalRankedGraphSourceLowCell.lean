import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowCell
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowMarks
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedFrameSupport

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection NativeLabel
open scoped Classical Matrix

noncomputable section

private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Source (P : Prover) (r : ℕ) [NeZero r] (S : Type*) :=
  Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows

/-- The positive forest estimate uses one phase per supported copy and
reads its outer product with the exact paired clear test and observer. -/
def originalRankedGraphPositiveForestBound {A O S R : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype R]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (plans : R → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (target : O → ℂ) (err : ℝ)
    (support : Finset (Fin p.length)) : Prop :=
  let raw := master.onPath f.1 f.2.1 f.2.2
  let record (x : R) := raw.transport (cell x).geometry
  let copies (x : R) := mbqcOriginalRosterGeometryCopies (cell x).geometry
  let cipher (x : R) := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows (cell x).geometry) (Equiv.refl Bool)).symm
  let a (x : R) (i : Fin p.length) := (record x).copyVector (cell x).columns leftFrame (cell x).left (copies x i)
  let b (x : R) (i : Fin p.length) := (record x).copyVector (cell x).columns rightFrame (cell x).right (copies x i)
  let keep (x : R) := (record x).pairedClearPass (cell x).columns (cell x).left (cell x).right leftFrame rightFrame η
  let read (x : R) := (record x).recordedTensorRead (copies x) (cell x).selected (cipher x) (keep x) ((cell x).guardedObserver f)
  ∀ phase : support → Fin 4, ∀ N : Matrix (Qubits P.n) (Rows p → Bool) ℂ,
    let z (x : R) := copywisePolarizedVector support (a x) (b x) phase
    acceptedL1 (centerAccepted target ((Fintype.card R : ℂ)⁻¹ • ∑ x : R, read x (copywiseOuterProduct (z x) (z x))
      (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))))) ≤ 2*err*graphEffectiveCipherMass N

/-- At a literal low row, the signed estimate follows from the positive
forest estimate on the same recorded observer. Both physical arms use
the touched copies of the single packed source support. -/
theorem originalRankedGraphSourceLowCell_centered {A O S R : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype R]
    {P : Prover} {p : List MBQCCopyPlan} {cap start r m : ℕ} [NeZero r]
    (master : MBQCOriginalRankedGraphRecord P p (Ref r m S) cap start) (f : master.LiteralPhysicalPath)
    (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (plans : R → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (hp : m = mbqcPlanVertices p) (hq : ∀ x, m = mbqcPlanVertices (plans x)) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits P.n) (Qubits P.n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : Ref r m S → ℂ) (aux : Matrix (Ref r m S) (Ref r m S) ℂ)
    (L Rcoeff : ∀ x, OriginalGraphSourceLabels (plans x) (hq x ▸ fit) marks equatorial → Source P r S)
    (ν ω : ∀ x, OriginalGraphSourceLabels (plans x) (hq x ▸ fit) marks equatorial)
    (u v : MBQCOriginalRosterCoherentSide P.n p (Ref r m S) 0)
    (leftFrame rightFrame : ℕ → Bool)
    (d : ℕ) (hMarks : marks.card ≤ d) (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err)
    (hLeft : ∀ x, (cell x).left =
      originalGraphSourceCommonSide (plans x) (hq x) fit marks equatorial H conjugate pauli count bound η (L x) (ν x))
    (hRight : ∀ x, (cell x).right =
      originalGraphSourceCommonSide (plans x) (hq x) fit marks equatorial H conjugate pauli count bound η (Rcoeff x) (ω x))
    (hCipherL : ∀ x, u.cipher = (cell x).left.cipher.submatrix id (mbqcOriginalRosterGeometryBasis (cell x).geometry (Ref r m S) 0))
    (hCipherR : ∀ x, v.cipher = (cell x).right.cipher.submatrix id (mbqcOriginalRosterGeometryBasis (cell x).geometry (Ref r m S) 0))
    (hChargeL : ∀ x, mbqcOriginalRosterGeometryCharacters (cell x).geometry 0 u.charge = (cell x).left.charge)
    (hChargeR : ∀ x, mbqcOriginalRosterGeometryCharacters (cell x).geometry 0 v.charge = (cell x).right.charge) :
    let E := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p (hp ▸ fit) marks equatorial)
    let Frame := MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) =>
      decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))
    let table (b : Frame) := MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) b.val)
    ∀ leftChoice rightChoice : Frame, table leftChoice = leftFrame → table rightChoice = rightFrame →
    originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err (mbqcTouchedCopies p marks) →
    let raw := master.onPath f.1 f.2.1 f.2.2
    let Ω := amplitudeDensity (aux *ᵥ η)
    let ml := ({raw with frame := leftFrame} : MBQCOriginalRankedGraphRecord P p (Ref r m S) cap start).referenceMass columns u Ω
    let mr := ({raw with frame := rightFrame} : MBQCOriginalRankedGraphRecord P p (Ref r m S) cap start).referenceMass columns v Ω
    acceptedL1 (centerAccepted target ((Fintype.card R : ℂ)⁻¹ • ∑ x : R, (cell x).output leftFrame rightFrame aux f)) ≤
      4*16^d*err*Real.sqrt (ml*mr) := by
  intro E Frame table leftChoice rightChoice hTableL hTableR hPositive raw Ω ml mr
  let touched := mbqcTouchedCopies p marks
  have hTouched : touched.card ≤ d := (mbqcTouchedCopies_card_le p marks).trans hMarks
  have hClearL (x : R) :
      (cell x).left.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans x)) η := by
    rw [hLeft x]
    rfl
  have hClearR (x : R) :
      (cell x).right.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans x)) η := by
    rw [hRight x]
    rfl
  refine originalRankedGraphLowCell_centered master f columns plans cell u v leftFrame rightFrame η aux
    touched touched d hTouched hTouched target err hErr hCipherL hCipherR hChargeL hChargeR hClearL hClearR ?_ ?_
  · intro x i hi
    have hSupport (choice : Frame) :=
      originalGraphSourceFrameTable_support (cell x).geometry (hp ▸ fit) (hq x ▸ fit) marks equatorial choice
    have hAgreement := originalRankedGraphSourceCopyVectors_agree raw (cell x).geometry (hq x) fit
      marks equatorial H conjugate pauli count bound η (L x) (Rcoeff x) (ν x) (ω x) (cell x).columns leftFrame rightFrame
      (fun j hj hBit => hSupport leftChoice j hj ((congrFun hTableL j).trans hBit))
      (fun j hj hBit => hSupport rightChoice j hj ((congrFun hTableR j).trans hBit))
    simp only [Finset.union_self] at hi
    let record := raw.transport (cell x).geometry
    let copy := mbqcOriginalRosterGeometryCopies (cell x).geometry i
    change record.copyVector (cell x).columns leftFrame (cell x).left copy =
      record.copyVector (cell x).columns rightFrame (cell x).right copy
    rw [hLeft x,hRight x]
    exact hAgreement i hi
  · let positive := originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err
    change positive (touched ∪ touched)
    exact (congrArg positive (Finset.union_self touched)).mpr hPositive

end

end QSampVerif.HNTest.NativeMeasurement
