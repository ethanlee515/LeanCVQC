import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCleanColumns
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTerminalWeight

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev I (p : List MBQCCopyPlan) := Fin p.length
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : I p, Fin p[i].shape.rows
private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Selected (v d : ℕ) (jobs : List PreparationTreeKind) := Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Vertices (p : List MBQCCopyPlan) := Σ i : I p, MBQCOriginalRosterVertex p 0 i
private abbrev Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- Polarizing copies touched by the source leaves every unmarked,
unflipped selected leaf proportional to its original ideal column. -/
theorem originalRosterGraphRecordedPolarizedColumns_clean {P : Prover} {S J : Type*}
    [Fintype S] [DecidableEq S] [DecidableEq J] {K e z cap start : ℕ}
    (hv : 1 ≤ v) (fit : mbqcPlanVertices (Plans v d bits π jobs tapes) ≤ K)
    (marks : Finset (Fin K)) :
    let plans := Plans v d bits π jobs tapes
    ∀ (eq : Fin e ↪ Vertices plans) (co : Fin z ↪ Vertices plans),
    (∀ j, let a := eq j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    (∀ j, let a := co j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    ∀ (X : Label e z → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
      (ν : Label e z) (η : S → ℂ) (r : MBQCOriginalRankedGraphRecord P plans S cap start)
      (hCols : ∀ i : I plans, 0 < plans[i].shape.columns) (leftFrame rightFrame : ℕ → Bool)
      (right : MBQCOriginalRosterCoherentSide P.n plans S 0)
      (copies : J ≃ I plans) (support : Finset J),
    (∀ i ∈ support, copies i ∈ mbqcTouchedCopies plans marks) →
    ∀ (phase : support → Fin 4) (dec : NativeFramedOutcomes r.width r.accepts 0 r.count),
    let input := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let left := mbqcOriginalRosterSourceFourierSide eq co X input ν
    r.pairedClearPass hCols left right leftFrame rightFrame η dec →
    let u := copywisePolarizedVector support
      (fun i => r.copyVector hCols leftFrame left (copies i))
      (fun i => r.copyVector hCols rightFrame right (copies i)) phase
    let physical := copies.piCongr (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
      (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u
    let factor (i : I plans) (x : Fin plans[i].shape.rows → Bool) :=
      (physical i).ofLp (r.decodedCopies dec i,x)
    ∀ (discarded : Drop R.originalRosterTerminalByLeaf → Bool) (a : Leaves d jobs),
      a ∉ R.originalRosterGraphRecordBad marks r.pauli →
      ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
        c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  intro plans eq co hEq hCo X ν η r hCols leftFrame rightFrame right copies support hSupport phase dec
    input left hPass u physical factor discarded a hClean
  let i := R.originalRosterLeafCopyEmbedding a
  let index := copies.symm i
  have hCopy : copies index = i := copies.apply_symm_apply i
  have hOutside : index ∉ support := by
    intro hInside
    have hTouched : i ∈ mbqcTouchedCopies plans marks := hCopy ▸ hSupport index hInside
    exact hClean (Finset.mem_filter.mpr ⟨Finset.mem_univ a,Or.inl hTouched⟩)
  have hPhysical : physical i = r.copyVector hCols leftFrame left i := by
    have hAt : physical (copies index) = u index := by
      unfold physical
      exact copies.piCongr_apply_apply
        (W := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
        (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
        (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u index
    have hUnchanged : u index = r.copyVector hCols leftFrame left (copies index) := by
      simp only [u,copywisePolarizedVector,dif_neg hOutside]
    exact hCopy ▸ (hAt.trans hUnchanged)
  let first (j : I plans) (x : Fin plans[j].shape.rows → Bool) :=
    r.copyFactor hCols leftFrame left j (r.decodedCopies dec j,x)
  have hFactor : factor i = first i := by
    funext x
    simp only [factor,first,hPhysical,MBQCOriginalRankedGraphRecord.copyVector,WithLp.ofLp_toLp]
  have hColumn : R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
      R.originalRosterGraphRecordColumns first discarded a.1 a.2 := by
    funext w
    unfold originalRosterGraphRecordColumns mbqcOriginalSelectedLeafColumn
    exact congrFun hFactor _
  obtain ⟨c,hc⟩ := R.originalRosterGraphRecordedCopyColumns_clean hv fit marks eq co hEq hCo X ν η r hCols
    leftFrame dec hPass.1 discarded a hClean
  exact ⟨c,hColumn.trans hc⟩

private theorem terminalPad_unit {A O : Type*} [Fintype A] [DecidableEq A]
    (p : A → ZMod 2 × ZMod 2) (G : Matrix O (A → Bool) ℂ) (u : (A → Bool) → ℂ) :
    G.submatrix id (Prod.fst : ((A → Bool) × Unit) → (A → Bool)) *ᵥ
        (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ fun x => u x.1) =
      G *ᵥ (rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val) *ᵥ u) := by
  let K : Matrix (A → Bool) (A → Bool) ℂ := rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val)
  have hPad : (K ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ (fun x : (A → Bool) × Unit => u x.1) =
      fun x : (A → Bool) × Unit => (K *ᵥ u) x.1 := by
    ext ⟨x,⟨⟩⟩
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_unique,Matrix.kronecker_apply,
      Matrix.one_apply,if_true,mul_one]
  change _ *ᵥ ((K ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ _) = _
  rw [hPad]
  ext o
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_unique,Matrix.submatrix_apply,id_eq]
  rfl

/-- The full original selected-pad mean of an effective ciphertext
charges exactly its normalized ciphertext reference times the clear mass. -/
theorem originalGraphRecordedSelectedPad_meanWeight {A O : Type*} [Fintype A] [Fintype O]
    (G : Matrix O (A → Bool) ℂ) (u : (A → Bool) → ℂ) :
    (Fintype.card (A → ZMod 2 × ZMod 2) : ℝ)⁻¹ * ∑ p : A → ZMod 2 × ZMod 2,
      bornWeight (G *ᵥ (rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val) *ᵥ u)) =
      bornWeight u * graphEffectiveCipherMass G := by
  let B := A → Bool
  let F : Matrix O (B × Unit) ℂ := G.submatrix id Prod.fst
  let η : Unit → ℂ := fun _ => 1
  let aux : Matrix Unit Unit ℂ := 1
  have hAttach : F * ciphertextAuxAttach B η = G := by
    ext o a
    simp only [F,η,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_unique,Matrix.submatrix_apply,id_eq,
      ciphertextAuxAttach,Matrix.of_apply,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single a]
    · exact if_pos rfl
    · intro b _ hb
      exact if_neg hb
    · exact fun h => (h (Finset.mem_univ a)).elim
  have hMass := graphEffectiveCipherMass_attach F η
  rw [hAttach] at hMass
  have hTrace := mbqcOriginalTerminalCoherentFrame_meanWeight (I := A) (fun _ => (0,0)) (fun _ => 0) aux F u η
  simp only [mbqcOriginalTerminalCoherentFrame_bornWeight,aux,Matrix.one_mulVec,amplitudeDensity] at hTrace
  rw [← hMass] at hTrace
  refine (congrArg ((Fintype.card (A → ZMod 2 × ZMod 2) : ℝ)⁻¹ * ·) ?_).trans hTrace
  refine Finset.sum_congr rfl fun p _ => congrArg bornWeight ?_
  simpa only [F,η,mul_one] using (terminalPad_unit p G u).symm

/-- One exact positive tensor branch enters the original Four and CCZ
continuation on the actual selected leaf columns and the scalar from
its unselected clear terminal records. -/
theorem originalRosterGraphRecordedPositiveKet {P : Prover} {S J Q : Type*}
    [Fintype S] [DecidableEq S] [Fintype J] {cap start : ℕ} :
    let plans := Plans v d bits π jobs tapes
    ∀ (r : MBQCOriginalRankedGraphRecord P plans S cap start) (copies : J ≃ I plans)
      (cipher : (Rows plans → Bool) → Q)
      (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
      (dec : NativeFramedOutcomes r.width r.accepts 0 r.count)
      (pad : Selected v d jobs → ZMod 2 × ZMod 2)
      (z a : Drop R.originalRosterTerminalByLeaf → Bool),
    let selected := R.originalRosterTerminalByLeaf
    let physical := copies.piCongr (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
      (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u
    let factor (i : I plans) (x : Fin plans[i].shape.rows → Bool) :=
      (physical i).ofLp (r.decodedCopies dec i,x)
    let columns := R.originalRosterGraphRecordColumns factor a
    let scalar := R.originalRosterGraphRecordSpectator factor a (fun _ : Unit => 1)
    let G := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
    let ψ (y : Selected v d jobs → Bool) :=
      ∏ i : J, (u i).ofLp (r.decodedCopies dec (copies i),fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
    G *ᵥ (rowTensor (fun i => pauliX ^ (pad i).1.val * pauliZ ^ (pad i).2.val) *ᵥ ψ) =
      G.submatrix id Prod.fst *ᵥ (mbqcOriginalTerminalBankPauli pad (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterGraphColumnVector columns scalar) := by
  intro plans r copies cipher u N dec pad z a selected physical factor columns scalar G ψ
  have hψ (y : Selected v d jobs → Bool) : ψ y = originalRosterGraphColumnVector columns scalar (y,()) := by
    let f (i : I plans) := factor i (fun j => mbqcOriginalTerminalMergedWord selected a y ⟨i,j⟩)
    have hFactor (i : J) : (u i).ofLp (r.decodedCopies dec (copies i),
        fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩) = f (copies i) := by
      have hPhysical : physical (copies i) = u i := by
        unfold physical
        exact copies.piCongr_apply_apply
          (W := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
          (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
          (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u i
      simp only [f,factor,hPhysical]
    calc
      ψ y = ∏ i : J, f (copies i) := Finset.prod_congr rfl fun i _ => hFactor i
      _ = ∏ i : I plans, f i := copies.prod_comp f
      _ = _ := R.originalRosterGraphRecordSelectedProduct factor a y
  have hVector : (fun x : (Selected v d jobs → Bool) × Unit => ψ x.1) = originalRosterGraphColumnVector columns scalar := by
    funext ⟨y,⟨⟩⟩
    exact hψ y
  rw [← hVector]
  exact (terminalPad_unit pad G ψ).symm

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
