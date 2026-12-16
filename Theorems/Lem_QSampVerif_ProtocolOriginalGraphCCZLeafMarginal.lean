import Theorems.Lem_QSampVerif_ProtocolOriginalGraphSelectedColumnTransport
import Theorems.Lem_QSampVerif_ProtocolNativeGraphClearMarginalTransport

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14700
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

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

/-- The selected CCZ column reads a local real-copy amplitude on the
chronological decoded word and the original omitted clear rows. -/
def OriginalRosterCCZLeafMarginalSpec
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hRows : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [DecidableEq J] {cap start : ℕ}
    (leaf : PreparationRosterLeaf d jobs)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start) (copies : J ≃ Fin (Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (Plans v d bits π jobs tapes).length, 0 < (Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (Plans v d bits π' jobs tapes').length, 0 < (Plans v d bits π' jobs tapes')[i].shape.columns) : Prop :=
  let p := Plans v d bits π jobs tapes
  let q := Plans v d bits π' jobs tapes'
  let t := r.transport h
  let copies' := copies.trans (mbqcOriginalRosterGeometryCopies h)
  let i := L.originalRosterLeafCopyEmbedding leaf
  ∀ (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
      (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0),
    mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge →
    mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge →
    ∀ (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
      (dl : MBQCOriginalDecodedWords r.width 0 r.count) (dr : MBQCOriginalDecodedWords t.width 0 t.count)
      (zl : Drop L.originalRosterTerminalByLeaf → Bool) (zr : Drop R.originalRosterTerminalByLeaf → Bool),
    r.graphCopyClearLabel_geometry h L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf hRows i
      (r.graphCopyClearLabelOf L.originalRosterTerminalByLeaf dl zl i) =
      t.graphCopyClearLabelOf R.originalRosterTerminalByLeaf dr zr (mbqcOriginalRosterGeometryCopies h i) →
    let u := copywisePolarizedVector support (fun j => r.copyVector cp l left (copies j))
      (fun j => r.copyVector cp b right (copies j)) phase
    let u' := copywisePolarizedVector support (fun j => t.copyVector cq l left' (copies' j))
      (fun j => t.copyVector cq b right' (copies' j)) phase
    let W := copies.piCongr (Z := fun j => EuclideanSpace ℂ (r.RecordedCopyBasis j)) (fun _ => Equiv.refl _) u
    let W' := copies'.piCongr (Z := fun j => EuclideanSpace ℂ (t.RecordedCopyBasis j)) (fun _ => Equiv.refl _) u'
    let f (j : Fin p.length) (x : Fin p[j].shape.rows → Bool) := (W j).ofLp (r.splitRecord dl j,x)
    let g (j : Fin q.length) (x : Fin q[j].shape.rows → Bool) := (W' j).ofLp (t.splitRecord dr j,x)
    L.originalRosterGraphRecordColumns f zl leaf.1 leaf.2 = R.originalRosterGraphRecordColumns g zr leaf.1 leaf.2

/-- The normalized forest can use one CCZ column for every common
local clear label, even when other copies have different clear replies. -/
theorem originalRosterCCZColumn_onLocalLabel
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (h : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hRows : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [DecidableEq J] {cap start : ℕ}
    (leaf : PreparationRosterLeaf d jobs) (hKind : jobs[leaf.1] = .ccz)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start) (copies : J ≃ Fin (Plans v d bits π jobs tapes).length)
    (cp : ∀ i : Fin (Plans v d bits π jobs tapes).length, 0 < (Plans v d bits π jobs tapes)[i].shape.columns)
    (cq : ∀ i : Fin (Plans v d bits π' jobs tapes').length, 0 < (Plans v d bits π' jobs tapes')[i].shape.columns) :
    OriginalRosterCCZLeafMarginalSpec L R h hRows leaf r copies cp cq := by
  delta OriginalRosterCCZLeafMarginalSpec
  intro p q t copies' i left right left' right' hl hr l b support phase dl dr zl zr hLabel u u' W W' f g
  let j := mbqcOriginalRosterGeometryCopies h i
  let E := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
  let keep := L.originalRosterTerminalByLeaf
  let keep' := R.originalRosterTerminalByLeaf
  let carry := mbqcOriginalTerminalDiscardedWordsEquiv (mbqcOriginalRosterGeometryRows h) keep keep' hRows
  have hCopy : j = R.originalRosterLeafCopyEmbedding leaf := L.originalRosterLeafCopyEmbedding_of_selection R hSelect h leaf
  have hPlan : p[i] = q[j] :=
    (L.originalRosterCCZLeafCopy_plan_of_code R hCode leaf hKind).trans (congrArg (fun j : Fin q.length => q[j]) hCopy.symm)
  have hReal : p[i].shape.trapColor = none :=
    (congrArg (fun plan : MBQCCopyPlan => plan.shape.trapColor) (L.originalRosterLeafCopy_plan leaf)).trans rfl
  have hDecoded : cast (r.copyRecord_geometry h i) (r.splitRecord dl i) = t.splitRecord dr j :=
    congrArg Prod.fst hLabel
  have hFactor (x : Fin p[i].shape.rows → Bool) : f i x = g j (x ∘ E.symm) := by
    have hv := r.realPolarizedPhysicalCopyVector_localTransport h copies cp cq i hPlan hReal
      left right left' right' hl hr l b support phase (r.splitRecord dl i,x)
    change f i x = (W' j).ofLp (cast (r.copyRecord_geometry h i) (r.splitRecord dl i),x ∘ E.symm) at hv
    rw [hDecoded] at hv
    exact hv
  have hOther := (r.graphCopyClearLabelOf_geometry h keep keep' hRows dl zl i).symm.trans hLabel
  have hOmitted (j' : Fin q.length) (hj : j = j') (a : Fin q[j'].shape.rows)
      (ha : (⟨j',a⟩ : Rows q) ∉ Set.range keep') :
      carry zl ⟨⟨j',a⟩,ha⟩ = zr ⟨⟨j',a⟩,ha⟩ := by
    subst j'
    exact congrFun (congrArg Prod.snd hOther) ⟨a,ha⟩
  have hEntry (j' : Fin q.length) (hj : j = j') :
      let row := finCongr ((congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i)).trans
        (congrArg (fun k : Fin q.length => q[k].shape.rows) hj))
      ∀ x, f i x = g j' (x ∘ row.symm) := by
    subst j'
    exact hFactor
  have hAcross := originalRosterGraphRecordColumn_transport L R h hRows leaf hCopy f g zl (hEntry _ hCopy)
  exact hAcross.trans (originalRosterGraphRecordColumn_local R leaf g g (carry zl) zr rfl
    (hOmitted _ hCopy))

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
