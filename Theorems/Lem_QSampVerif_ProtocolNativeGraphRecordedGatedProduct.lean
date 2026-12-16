import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedHiddenSlices
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPolarizedProducts

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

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

variable {v d bits base ambient sourceRounds gates reports : ℕ}
  {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
  (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- On a full decoded graph word, the original discarded clear
coordinates determine both the selected leaf columns and the scalar
from the undisclosed copies. -/
def originalRosterGraphGatedSliceProduct {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S]
    {cap start : ℕ} :
    let plans := Plans v d bits π jobs tapes
    ∀ (r : MBQCOriginalRankedGraphRecord P plans S cap start) (copies : J ≃ Copies plans)
      (_u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
      (_dec : MBQCOriginalDecodedWords r.width 0 r.count) (_a : Drop R.originalRosterTerminalByLeaf → Bool),
      Columns v d jobs × (Unit → ℂ) := by
  intro plans r copies u dec a
  let physical := copies.piCongr (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
    (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u
  let factor (i : Copies plans) (x : Fin plans[i].shape.rows → Bool) :=
    (physical i).ofLp (r.splitRecord dec i,x)
  exact (R.originalRosterGraphRecordColumns factor a,R.originalRosterGraphRecordSpectator factor a (fun _ : Unit => 1))

/-- The exact positive slice is the uniform mean of the physical
selected-pad reader on its original leaf product. The unrestricted
graph and paired-clear gates remain in the row. -/
theorem originalRosterGraphRecordedGatedSlice_product {P : Prover} {S J Q O : Type*}
    [Fintype S] [DecidableEq S] [Fintype J] {cap start : ℕ} :
    let plans := Plans v d bits π jobs tapes
    ∀ (r : MBQCOriginalRankedGraphRecord P plans S cap start) (copies : J ≃ Copies plans)
      (cipher : (Rows plans → Bool) → Q)
      (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
      (observe : Pad v d jobs → Den P →ₗ[ℂ] (O → ℂ))
      (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
      (dec : MBQCOriginalDecodedWords r.width 0 r.count) (a z : Drop R.originalRosterTerminalByLeaf → Bool),
    let selected := R.originalRosterTerminalByLeaf
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    let product := R.originalRosterGraphGatedSliceProduct r copies u dec a
    let G := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
    (r.recordedTensorGatedSlice copies selected cipher keep observe u N dec a z).1 =
      if hd : pass dec then
        if keep (strict.symm ⟨dec,hd⟩) then (Fintype.card (Pad v d jobs) : ℂ)⁻¹ •
          ∑ p : Pad v d jobs, observe p (amplitudeDensity (G.submatrix id Prod.fst *ᵥ
            (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ
              originalRosterGraphColumnVector product.1 product.2)))
        else 0
      else 0 := by
  intro plans r copies cipher keep observe u N dec a z selected pass strict product G
  by_cases hd : pass dec
  · have hd' : mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count dec := hd
    let accepted := strict.symm ⟨dec,hd⟩
    have hDecoded : r.decodedCopies accepted = r.splitRecord dec := by
      change r.splitRecord (strict accepted).val = r.splitRecord dec
      rw [strict.apply_symm_apply]
    by_cases hk : keep (strict.symm ⟨dec,hd⟩)
    · have hk' : keep ((mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count).symm ⟨dec,hd'⟩) := hk
      simp only [MBQCOriginalRankedGraphRecord.recordedTensorGatedSlice,dif_pos hd,dif_pos hd',if_pos hk,if_pos hk']
      refine congrArg₂ (fun (c : ℂ) (f : O → ℂ) => c • f) ?_ ?_
      · apply congrArg (fun n : ℕ => (n : ℂ)⁻¹)
        simp only [← Nat.card_eq_fintype_card]
      · refine Finset.sum_congr (by ext p; simp) fun p _ => congrArg (fun ket => observe p (amplitudeDensity ket)) ?_
        let words : Fintype (Selected v d jobs → Bool) := inferInstance
        let classicalWords := @Pi.instFintype (Selected v d jobs) (fun _ => Bool) (Classical.decEq _) inferInstance
          (fun _ => Bool.fintype)
        let M := rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val)
        let ψ (y : Selected v d jobs → Bool) := ∏ i : J, (u i).ofLp (r.splitRecord dec (copies i),
          fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
        have hVec : @Matrix.mulVec _ _ ℂ _ classicalWords M ψ = @Matrix.mulVec _ _ ℂ _ words M ψ :=
          congrArg (fun F => @Matrix.mulVec _ _ ℂ _ F M ψ) (Subsingleton.elim classicalWords words)
        change @Matrix.mulVec _ _ ℂ _ classicalWords G (@Matrix.mulVec _ _ ℂ _ classicalWords M ψ) = _
        rw [hVec]
        have hG (w : (Selected v d jobs → Bool) → ℂ) :
            @Matrix.mulVec _ _ ℂ _ classicalWords G w = @Matrix.mulVec _ _ ℂ _ words G w :=
          congrArg (fun F => @Matrix.mulVec _ _ ℂ _ F G w) (Subsingleton.elim classicalWords words)
        rw [hG]
        have hKet := R.originalRosterGraphRecordedPositiveKet r copies cipher u N accepted p z a
        dsimp only at hKet
        simpa only [product,originalRosterGraphGatedSliceProduct,hDecoded,G,selected] using hKet
    · have hk' : ¬ keep ((mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count).symm ⟨dec,hd'⟩) := hk
      simp only [MBQCOriginalRankedGraphRecord.recordedTensorGatedSlice,dif_pos hd,dif_pos hd',if_neg hk,if_neg hk']
  · have hd' : ¬ mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count dec := hd
    simp only [MBQCOriginalRankedGraphRecord.recordedTensorGatedSlice,dif_neg hd,dif_neg hd']

/-- The clear mass of a kept decoded slice is exactly the norm of
its selected original columns and its discarded spectator. -/
theorem originalRosterGraphRecordedGatedSlice_clearMass {P : Prover} {S J : Type*}
    [Fintype S] [DecidableEq S] [Fintype J] {cap start : ℕ} :
    let plans := Plans v d bits π jobs tapes
    ∀ (r : MBQCOriginalRankedGraphRecord P plans S cap start) (copies : J ≃ Copies plans)
      (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
      (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
      (dec : MBQCOriginalDecodedWords r.width 0 r.count) (a : Drop R.originalRosterTerminalByLeaf → Bool),
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    ∀ (hd : pass dec), keep (strict.symm ⟨dec,hd⟩) →
    let product := R.originalRosterGraphGatedSliceProduct r copies u dec a
    r.recordedTensorGatedClearMass copies R.originalRosterTerminalByLeaf keep u dec a =
      bornWeight (fun y : Selected v d jobs → Bool => originalRosterGraphColumnVector product.1 product.2 (y,())) := by
  intro plans r copies keep u dec a pass strict hd hk product
  let selected := R.originalRosterTerminalByLeaf
  let physical := copies.piCongr (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
    (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u
  let factor (i : Copies plans) (x : Fin plans[i].shape.rows → Bool) :=
    (physical i).ofLp (r.splitRecord dec i,x)
  let ψ (y : Selected v d jobs → Bool) := ∏ i : J, (u i).ofLp (r.splitRecord dec (copies i),
    fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
  have hψ (y : Selected v d jobs → Bool) : ψ y = originalRosterGraphColumnVector product.1 product.2 (y,()) := by
    let f (i : Copies plans) := factor i (fun j => mbqcOriginalTerminalMergedWord selected a y ⟨i,j⟩)
    have hFactor (i : J) : physical (copies i) = u i :=
      copies.piCongr_apply_apply (W := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
        (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
        (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u i
    calc
      ψ y = ∏ i : J, f (copies i) := Finset.prod_congr rfl fun i _ => by simp only [f,factor,hFactor]
      _ = ∏ i : Copies plans, f i := copies.prod_comp f
      _ = _ := R.originalRosterGraphRecordSelectedProduct factor a y
  have hd' : mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count dec := hd
  have hk' : keep ((mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count).symm ⟨dec,hd'⟩) := hk
  simp only [MBQCOriginalRankedGraphRecord.recordedTensorGatedClearMass,dif_pos hd',if_pos hk']
  let words : Fintype (Selected v d jobs → Bool) := inferInstance
  let classicalWords := @Pi.instFintype (Selected v d jobs) (fun _ => Bool) (Classical.decEq _) inferInstance
    (fun _ => Bool.fintype)
  calc
    @bornWeight _ classicalWords ψ = @bornWeight _ words ψ :=
      congrArg (fun w => @bornWeight _ w ψ) (Subsingleton.elim classicalWords words)
    _ = _ := congrArg (fun f => @bornWeight _ words f) (funext hψ)

/-- On a kept decoded graph word, the literal polarized product has
the original ideal columns outside the witnessed graph faults. -/
theorem originalRosterGraphPackedGatedSlice_clean
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {p : List MBQCCopyPlan}
    {r m cap start : ℕ} [NeZero r] (hv : 1 ≤ v)
    (geom : p.map MBQCCopyPlan.dimensions = (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hm : m = mbqcPlanVertices (Plans v d bits π jobs tapes)) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : Ref r m S → ℂ) :
    let plans := Plans v d bits π jobs tapes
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
        c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  intro plans Letters L K ν ω raw columns leftFrame rightFrame left right copies support phase dec hd accepted hClear u
    discarded a hClean
  have hDecoded : raw.decodedCopies accepted = raw.splitRecord dec := by
    change raw.splitRecord ((mbqcOriginalStrictRecordEquiv raw.width raw.accepts 0 raw.count) accepted).val = _
    rw [show (mbqcOriginalStrictRecordEquiv raw.width raw.accepts 0 raw.count) accepted = ⟨dec,hd⟩ from
      (mbqcOriginalStrictRecordEquiv raw.width raw.accepts 0 raw.count).apply_symm_apply _]
  have h := R.originalRosterGraphPackedPolarizedColumns_clean hv geom hm fit marks equatorial H conjugate pauli count bound η
    L K ν ω raw columns leftFrame rightFrame phase accepted hClear discarded a hClean
  simpa only [originalRosterGraphGatedSliceProduct,hDecoded] using h

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
