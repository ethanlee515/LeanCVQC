import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceLowCell
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedHiddenSlices

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- In a common selected chart, the positive forest premise for the
literal pair cells follows from the hidden-averaged centered bound on
each gated decoded word and each pair of discarded words. -/
theorem originalRankedGraphPositiveForestBound_of_hiddenSlices {A O S X : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype X]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (plans : X → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (selected : A ↪ Rows p)
    (hSelected : ∀ x a, mbqcOriginalRosterGeometryRows (cell x).geometry (selected a) = (cell x).selected a)
    (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err)
    (support : Finset (Fin p.length)) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let Discard := Drop selected → Bool
    let raw := master.onPath f.1 f.2.1 f.2.2
    let D := MBQCOriginalDecodedWords raw.width 0 raw.count
    let record (x : X) := raw.transport (cell x).geometry
    let copies (x : X) := mbqcOriginalRosterGeometryCopies (cell x).geometry
    let rows (x : X) := mbqcOriginalRosterGeometryRows (cell x).geometry
    let cipher (x : X) := (Equiv.arrowCongr (rows x) (Equiv.refl Bool)).symm
    let decoded (x : X) := Equiv.cast (raw.decodedWords_geometry (cell x).geometry)
    let discarded (x : X) := mbqcOriginalTerminalDiscardedWordsEquiv (rows x) selected (cell x).selected (hSelected x)
    let left (x : X) (i : Fin p.length) :=
      (record x).copyVector (cell x).columns leftFrame (cell x).left (copies x i)
    let right (x : X) (i : Fin p.length) :=
      (record x).copyVector (cell x).columns rightFrame (cell x).right (copies x i)
    let polarized (phase : support → Fin 4) (x : X) := copywisePolarizedVector support (left x) (right x) phase
    let keep (x : X) := (record x).pairedClearPass (cell x).columns (cell x).left (cell x).right leftFrame rightFrame η
    let slice (phase : support → Fin 4) (N : Matrix (Qubits P.n) (Rows p → Bool) ℂ)
        (x : X) (d : D) (a z : Discard) :=
      (record x).recordedTensorGatedSlice (copies x) (cell x).selected (cipher x) (keep x) ((cell x).guardedObserver f)
        (polarized phase x) N (decoded x d) (discarded x a) (discarded x z)
    (∀ phase N d a z, acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, (slice phase N x d a z).1)) ≤
      (2*err) * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, (slice phase N x d a z).2)) →
    originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err support := by
  intro _ _ Discard raw D record copies rows cipher decoded discarded left right polarized keep slice hSlice
  unfold originalRankedGraphPositiveForestBound
  intro raw' record' copies' cipher' left' right' keep' read phase N vec
  have hNorm (x : X) (i : Fin p.length) : ‖polarized phase x i‖ ≤ 1 :=
    (record x).polarizedRecordedCopyVector_norm_le (copies x) (cell x).columns (cell x).left (cell x).right
      leftFrame rightFrame support phase i
  exact raw.transportedRecordedTensorRead_centered_of_hiddenSlices plans (fun x => (cell x).geometry)
    selected (fun x => (cell x).selected) hSelected keep (fun x => (cell x).guardedObserver f)
    (polarized phase) hNorm N target (2*err) (by positivity) (hSlice phase N)

/-- In each fixed ciphertext slice, keep the graph and clear
refinements inside the hidden physical forest bound on the literal
polarized pair cells. -/
theorem originalRankedGraphPositiveForestBound_of_hiddenCipherSlices {A O S X : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype X]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (plans : X → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (selected : A ↪ Rows p)
    (hSelected : ∀ x a, mbqcOriginalRosterGeometryRows (cell x).geometry (selected a) = (cell x).selected a)
    (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (target : O → ℂ) (err : ℝ)
    (support : Finset (Fin p.length)) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let Discard := Drop selected → Bool
    let raw := master.onPath f.1 f.2.1 f.2.2
    let D := MBQCOriginalDecodedWords raw.width 0 raw.count
    let record (x : X) := raw.transport (cell x).geometry
    let copies (x : X) := mbqcOriginalRosterGeometryCopies (cell x).geometry
    let rows (x : X) := mbqcOriginalRosterGeometryRows (cell x).geometry
    let cipher (x : X) := (Equiv.arrowCongr (rows x) (Equiv.refl Bool)).symm
    let decoded (x : X) := Equiv.cast (raw.decodedWords_geometry (cell x).geometry)
    let discarded (x : X) := mbqcOriginalTerminalDiscardedWordsEquiv (rows x) selected (cell x).selected (hSelected x)
    let left (x : X) (i : Fin p.length) :=
      (record x).copyVector (cell x).columns leftFrame (cell x).left (copies x i)
    let right (x : X) (i : Fin p.length) :=
      (record x).copyVector (cell x).columns rightFrame (cell x).right (copies x i)
    let polarized (phase : support → Fin 4) (x : X) := copywisePolarizedVector support (left x) (right x) phase
    let keep (x : X) := (record x).pairedClearPass (cell x).columns (cell x).left (cell x).right leftFrame rightFrame η
    let G (N : Matrix (Qubits P.n) (Rows p → Bool) ℂ) (z : Discard) :=
      N.submatrix id (mbqcOriginalTerminalMergedWord selected z)
    let slice (phase : support → Fin 4) (N : Matrix (Qubits P.n) (Rows p → Bool) ℂ)
        (x : X) (d : D) (a z : Discard) :=
      (record x).recordedTensorGatedSlice (copies x) (cell x).selected (cipher x) (keep x) ((cell x).guardedObserver f)
        (polarized phase x) N (decoded x d) (discarded x a) (discarded x z)
    (∀ phase N z, acceptedL1
      (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, ∑ d : D, ∑ a : Discard, (slice phase N x d a z).1)) ≤
      (2*err) * graphEffectiveCipherMass (G N z)) →
    originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err support := by
  intro _ _ Discard raw D record copies rows cipher decoded discarded left right polarized keep G slice hSlice
  unfold originalRankedGraphPositiveForestBound
  intro raw' record' copies' cipher' left' right' keep' read phase N vec
  exact raw.transportedRecordedTensorRead_centered_of_hiddenCipherSlices plans (fun x => (cell x).geometry)
    selected (fun x => (cell x).selected) hSelected keep (fun x => (cell x).guardedObserver f)
    (polarized phase) N target (2*err) (hSlice phase N)

/-- Conditional positive bounds give the full roster bound after
reindexing the exact original uniform law into its background and
hidden coordinates. -/
theorem originalRankedGraphPositiveForestBound_of_fibers {A O S X B Y : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype X] [Fintype B] [Fintype Y]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (plans : X → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err)
    (support : Finset (Fin p.length)) (E : X ≃ B × Y)
    (hFiber : ∀ b : B, originalRankedGraphPositiveForestBound master f
      (fun y => plans (E.symm (b,y))) (fun y => cell (E.symm (b,y))) leftFrame rightFrame η target err support) :
    originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err support := by
  unfold originalRankedGraphPositiveForestBound
  intro raw record copies cipher left right keep read phase N vec
  let out (x : X) := read x (copywiseOuterProduct (vec x) (vec x))
    (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N)))
  let row (b : B) := (Fintype.card Y : ℂ)⁻¹ • ∑ y : Y, out (E.symm (b,y))
  let bound := 2*err*graphEffectiveCipherMass N
  have hRegroup : ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, out x) =
      (Fintype.card B : ℂ)⁻¹ • ∑ b : B, row b :=
    nativeMBQCUniform_reindex_split E out (fun b y => out (E.symm (b,y))) (fun _ _ => rfl)
  have hLocal (b : B) : acceptedL1 (centerAccepted target (row b)) ≤ bound := hFiber b phase N
  have hNonneg : 0 ≤ bound := by
    unfold bound graphEffectiveCipherMass bornWeight
    positivity
  change acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, out x)) ≤ bound
  rw [hRegroup]
  refine (nativePhysicalCentered_average_le target row (fun _ => bound) hLocal).trans ?_
  by_cases hB : Fintype.card B = 0
  · simpa only [hB,Nat.cast_zero,inv_zero,zero_mul] using hNonneg
  · have hNonzero : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast hB
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hNonzero,one_mul,le_rfl]

/-- The visible preparation replies draw from the same ciphertext
budget after the joint hidden graph and forest estimate. -/
theorem originalRankedGraphHiddenRows_centered {X D A V O : Type*}
    [Fintype X] [Fintype D] [Fintype A] [Fintype V] [Fintype O]
    (target : O → ℂ) (out : X → D → A → O → ℂ) (visible : V → X → D → A → O → ℂ)
    (budget : V → ℝ) (err mass : ℝ) (hErr : 0 ≤ err)
    (hOut : ∀ x d a, out x d a = ∑ v, visible v x d a)
    (hBudget : ∑ v, budget v ≤ mass)
    (hVisible : ∀ v, acceptedL1
      (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x, ∑ d, ∑ a, visible v x d a)) ≤ 2*err*budget v) :
    acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x, ∑ d, ∑ a, out x d a)) ≤ 2*err*mass := by
  let row (v : V) := (Fintype.card X : ℂ)⁻¹ • ∑ x, ∑ d, ∑ a, visible v x d a
  have hSum : ((Fintype.card X : ℂ)⁻¹ • ∑ x, ∑ d, ∑ a, out x d a) = ∑ v, row v := by
    simp only [hOut,row,Finset.smul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
  have hTriangle : acceptedL1 (centerAccepted target (∑ v, row v)) ≤
      ∑ v, acceptedL1 (centerAccepted target (row v)) := by
    simp only [acceptedL1,map_sum,Finset.sum_apply]
    exact (Finset.sum_le_sum fun o _ => norm_sum_le _ _).trans_eq Finset.sum_comm
  rw [hSum]
  refine hTriangle.trans ((Finset.sum_le_sum fun v _ => hVisible v).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hBudget (by positivity)

end

end QSampVerif.HNTest.NativeMeasurement
