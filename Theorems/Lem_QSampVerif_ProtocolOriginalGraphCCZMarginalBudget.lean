import Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZLeafMarginal
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedGatedProduct
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphFaultGeometry

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] preparationRosterPlans mbqcOriginalRosterCuts

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
  {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] {cap start : ℕ}

/-- The graph mass budget of the retained CCZ copies on the reference roster.
The labels retain each selected copy's own decoded and discarded clear rows. -/
def originalRosterGraphCCZBudget
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (Plans v d bits π jobs tapes).length)
    (u : ∀ i, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
    (z : ∀ i : {i : J // copies i ∈ R.originalRosterGraphCCZCopies}, r.GraphCopyClearLabel R.originalRosterTerminalByLeaf (copies i.val)) : ℝ :=
  graphCopyClearMarginal (fun i => copies i ∈ R.originalRosterGraphCCZCopies)
    (fun i => r.graphCopyClearProjection R.originalRosterTerminalByLeaf (copies i)) (fun i x => ‖(u i).ofLp x‖^2) z

theorem originalRosterGraphCCZBudget_nonneg_sum_le
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (Plans v d bits π jobs tapes).length)
    (u : ∀ i, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∀ z, 0 ≤ R.originalRosterGraphCCZBudget r copies u z) ∧ (∑ z, R.originalRosterGraphCCZBudget r copies u z) ≤ 1 := by
  constructor
  · intro z
    unfold originalRosterGraphCCZBudget graphCopyClearMarginal
    exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => by
      split <;> first | exact sq_nonneg _ | exact le_rfl
  · unfold originalRosterGraphCCZBudget
    let mass (i : J) (x : r.RecordedCopyBasis (copies i)) := ‖(u i).ofLp x‖^2
    have hNorm (i : J) : (∑ x, mass i x) ≤ 1 := by
      have he : ‖u i‖^2 = ∑ x, mass i x := PiLp.norm_sq_eq_of_L2 _ (u i)
      rw [← he]
      nlinarith [hu i,norm_nonneg (u i)]
    have hSum := graphCopyClearMarginal_sum_le (fun i => copies i ∈ R.originalRosterGraphCCZCopies)
      (fun i => r.graphCopyClearProjection R.originalRosterTerminalByLeaf (copies i)) mass (fun i x => sq_nonneg ‖(u i).ofLp x‖) hNorm
    refine (le_of_eq ?_).trans hSum
    exact Finset.sum_congr (by ext x; simp only [Finset.mem_univ]) fun _ _ => rfl

/-- Reindex each private graph row's retained prefix on a reference roster of
the same physical code. The inherited gates contribute at most that roster's
CCZ budget, even when graph records on omitted copies change. -/
def OriginalRosterGraphCCZBudgetTransportSpec
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (Plans v d bits π jobs tapes).length, 0 < (Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (Plans v d bits π' jobs tapes').length, 0 < (Plans v d bits π' jobs tapes')[i].shape.columns)
    (t : MBQCOriginalRankedGraphRecord P (Plans v d bits π' jobs tapes') S cap start)
    (e : J ≃ Fin (Plans v d bits π' jobs tapes').length) : Prop :=
  let p := Plans v d bits π jobs tapes
  let q := Plans v d bits π' jobs tapes'
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  let _ : Fintype (Drop s') := Fintype.ofFinite _
  let _ : DecidableEq (Drop s') := Classical.decEq _
  ∀ (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
      (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0),
    mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge →
    mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge →
    ∀ (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
      (keep : NativeFramedOutcomes t.width t.accepts 0 t.count → Prop),
    let u := copywisePolarizedVector support (fun i => r.copyVector cp l left (copies i)) (fun i => r.copyVector cp b right (copies i)) phase
    let u' := copywisePolarizedVector support (fun i => t.copyVector cq l left' (e i)) (fun i => t.copyVector cq b right' (e i)) phase
    ∀ (ht : r.transport h = t) (he : copies.trans (mbqcOriginalRosterGeometryCopies h) = e),
    let label (dec : MBQCOriginalDecodedWords t.width 0 t.count) (a : Drop s' → Bool) (i : {i : J // copies i ∈ L.originalRosterGraphCCZCopies}) :=
      (r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).symm
        (cast (congrArg₂ (fun T i => T.GraphCopyClearLabel s' i) ht.symm
          (congrArg (fun E : J ≃ Fin q.length => E i.val) he.symm)) (t.graphCopyClearLabelOf s' dec a (e i.val)))
    ∀ z : ∀ i : {i : J // copies i ∈ L.originalRosterGraphCCZCopies}, r.GraphCopyClearLabel s (copies i.val),
      (∑ dec : MBQCOriginalDecodedWords t.width 0 t.count, ∑ a : Drop s' → Bool,
        if label dec a = z then t.recordedTensorGatedClearMass e s' keep u' dec a else 0) ≤
        L.originalRosterGraphCCZBudget r copies u z

theorem originalRosterGraphCCZBudget_transport
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (h : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (Plans v d bits π jobs tapes).length, 0 < (Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (Plans v d bits π' jobs tapes').length, 0 < (Plans v d bits π' jobs tapes')[i].shape.columns)
    (t : MBQCOriginalRankedGraphRecord P (Plans v d bits π' jobs tapes') S cap start)
    (e : J ≃ Fin (Plans v d bits π' jobs tapes').length) :
    OriginalRosterGraphCCZBudgetTransportSpec L R h hs r copies cp cq t e := by
  delta OriginalRosterGraphCCZBudgetTransportSpec
  intro p q s s' _ _ left right left' right' hl hr l b support phase keep u u' ht he
  subst t e
  let t := r.transport h
  let e := copies.trans (mbqcOriginalRosterGeometryCopies h)
  intro label z
  let retained (i : J) := copies i ∈ L.originalRosterGraphCCZCopies
  have hNorm (i : J) : ‖u' i‖ ≤ 1 :=
    t.polarizedRecordedCopyVector_norm_le e cq left' right' l b support phase i
  have hCopies (i : {i // retained i}) := L.originalRosterGraphCCZCopies_plan R hCode hSelect h (copies i.val) i.property
  have hBudget := r.realPolarizedGraphMarginal_transport h copies s s' hs cp cq retained
    (fun i => (hCopies i).2) (fun i => (hCopies i).1) left right left' right' hl hr l b support phase z
  change L.originalRosterGraphCCZBudget r copies u z = _ at hBudget
  let z' (i : {i // retained i}) := r.graphCopyClearLabel_geometry h s s' hs (copies i.val) (z i)
  have hMass := t.recordedTensorGatedClearMass_marginal_le e s' keep u' hNorm retained z'
  have hLabel (dec : MBQCOriginalDecodedWords t.width 0 t.count) (a : Drop s' → Bool) :
      label dec a = z ↔ ∀ i : {i // retained i}, t.graphCopyClearLabelOf s' dec a (e i.val) = z' i := by
    constructor
    · intro he i
      exact ((r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).apply_symm_apply _).symm.trans
        (congrArg (r.graphCopyClearLabel_geometry h s s' hs (copies i.val)) (congrFun he i))
    · intro ha
      funext i
      exact (congrArg (r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).symm (ha i)).trans
        ((r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).symm_apply_apply (z i))
  simp only [hLabel]
  refine (le_of_eq ?_).trans (hMass.trans_eq hBudget.symm)
  refine Finset.sum_congr rfl fun dec _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ∀ i : {i // retained i}, t.graphCopyClearLabelOf s' dec a (e i.val) = z' i
  · simp only [if_pos ha,t,e]
  · simp only [if_neg ha]

/-- Fixing a retained physical copy's reported and omitted clear rows fixes
the original gated product's selected CCZ column. -/
def OriginalRosterGraphCCZGatedLocalSpec
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (Plans v d bits π jobs tapes).length, 0 < (Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (Plans v d bits π' jobs tapes').length, 0 < (Plans v d bits π' jobs tapes')[i].shape.columns) : Prop :=
  let t := r.transport h
  let e := copies.trans (mbqcOriginalRosterGeometryCopies h)
  let p := Plans v d bits π jobs tapes
  let q := Plans v d bits π' jobs tapes'
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  ∀ (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
      (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0),
    mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge →
    mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge →
    ∀ (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
      (dl : MBQCOriginalDecodedWords r.width 0 r.count) (dr : MBQCOriginalDecodedWords t.width 0 t.count)
      (al : Drop s → Bool) (ar : Drop s' → Bool),
    let u := copywisePolarizedVector support (fun i => r.copyVector cp l left (copies i)) (fun i => r.copyVector cp b right (copies i)) phase
    let u' := copywisePolarizedVector support (fun i => t.copyVector cq l left' (e i)) (fun i => t.copyVector cq b right' (e i)) phase
    (∀ i : {i : J // copies i ∈ L.originalRosterGraphCCZCopies}, r.graphCopyClearLabelOf s dl al (copies i.val) =
      (r.graphCopyClearLabel_geometry h s s' hs (copies i.val)).symm (t.graphCopyClearLabelOf s' dr ar (e i.val))) →
    ∀ leaf : PreparationRosterLeaf d jobs, jobs[leaf.1] = .ccz →
      (L.originalRosterGraphGatedSliceProduct r copies u dl al).1 leaf.1 leaf.2 =
        (R.originalRosterGraphGatedSliceProduct t e u' dr ar).1 leaf.1 leaf.2

omit [Fintype J] in
theorem originalRosterGraphCCZGatedColumn_onLocalLabel
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (h : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (Plans v d bits π jobs tapes).length, 0 < (Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (Plans v d bits π' jobs tapes').length, 0 < (Plans v d bits π' jobs tapes')[i].shape.columns) :
    OriginalRosterGraphCCZGatedLocalSpec L R h hs r copies cp cq := by
  delta OriginalRosterGraphCCZGatedLocalSpec
  intro t e p q s s' left right left' right' hl hr l b support phase dl dr al ar u u' hLocal leaf hKind
  let i := L.originalRosterLeafCopyEmbedding leaf
  have hi : i ∈ L.originalRosterGraphCCZCopies := ⟨leaf,hKind,rfl⟩
  have hCopy : copies (copies.symm i) = i := copies.apply_symm_apply i
  let j : {j : J // copies j ∈ L.originalRosterGraphCCZCopies} := ⟨copies.symm i,hCopy.symm ▸ hi⟩
  have hLocal' := hLocal j
  change r.graphCopyClearLabelOf s dl al (copies (copies.symm i)) =
    (r.graphCopyClearLabel_geometry h s s' hs (copies (copies.symm i))).symm
      (t.graphCopyClearLabelOf s' dr ar (mbqcOriginalRosterGeometryCopies h (copies (copies.symm i)))) at hLocal'
  rw [hCopy] at hLocal'
  let he := r.graphCopyClearLabel_geometry h s s' hs i
  have hLabel : he (r.graphCopyClearLabelOf s dl al i) = t.graphCopyClearLabelOf s' dr ar (mbqcOriginalRosterGeometryCopies h i) :=
    (congrArg he hLocal').trans (he.apply_symm_apply _)
  have eq := originalRosterCCZColumn_onLocalLabel L R hCode h hSelect hs leaf hKind r copies cp cq
  exact eq left right left' right' hl hr l b support phase dl dr al ar hLabel

omit [Fintype J] [DecidableEq J] in
/-- Every local label of the transported record has a representative on the
reference record's full decoded-and-discarded chart. -/
theorem originalRosterGraphCCZLabel_reference
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hs : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (copies : J ≃ Fin (Plans v d bits π jobs tapes).length) :
    let t := r.transport h
    let e := copies.trans (mbqcOriginalRosterGeometryCopies h)
    let s := L.originalRosterTerminalByLeaf
    let s' := R.originalRosterTerminalByLeaf
    ∀ (dr : MBQCOriginalDecodedWords t.width 0 t.count) (ar : Drop s' → Bool),
    ∃ (dl : MBQCOriginalDecodedWords r.width 0 r.count) (al : Drop s → Bool),
      ∀ i : J, r.graphCopyClearLabelOf s dl al (copies i) =
        (r.graphCopyClearLabel_geometry h s s' hs (copies i)).symm (t.graphCopyClearLabelOf s' dr ar (e i)) := by
  intro t e s s' dr ar
  let decoded := Equiv.cast (r.decodedWords_geometry h)
  let discarded := mbqcOriginalTerminalDiscardedWordsEquiv (mbqcOriginalRosterGeometryRows h) s s' hs
  let dl := decoded.symm dr
  let al := discarded.symm ar
  refine ⟨dl,al,fun i => ?_⟩
  have hLabel := r.graphCopyClearLabelOf_geometry h s s' hs dl al (copies i)
  change r.graphCopyClearLabel_geometry h s s' hs (copies i) (r.graphCopyClearLabelOf s dl al (copies i)) =
    t.graphCopyClearLabelOf s' (decoded dl) (discarded al) (e i) at hLabel
  rw [decoded.apply_symm_apply,discarded.apply_symm_apply] at hLabel
  let E := r.graphCopyClearLabel_geometry h s s' hs (copies i)
  exact (E.symm_apply_apply _).symm.trans (congrArg E.symm hLabel)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
