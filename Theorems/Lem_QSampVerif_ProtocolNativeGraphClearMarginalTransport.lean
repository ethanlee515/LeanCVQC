import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedClearMarginal
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRealRecord

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {A J : Type*} [Fintype J] {P : Prover} {p q : List MBQCCopyPlan}
  {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

private theorem rangeSelected_geometry (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (s : A ↪ Rows p) (s' : A ↪ Rows q) (hs : ∀ a, mbqcOriginalRosterGeometryRows h (s a) = s' a)
    (x : Rows p) : x ∈ Set.range s ↔ mbqcOriginalRosterGeometryRows h x ∈ Set.range s' := by
  let E := mbqcOriginalRosterGeometryRows h
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,(hs a).symm⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,E.injective ((hs a).trans ha)⟩

/-- The omitted rows on a particular copy move with the shared
selected-row chart. -/
def graphCopyDiscardedRows_geometry (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (s : A ↪ Rows p) (s' : A ↪ Rows q) (hs : ∀ a, mbqcOriginalRosterGeometryRows h (s a) = s' a)
    (i : Fin p.length) :
    GraphCopyDiscardedRows s i ≃ GraphCopyDiscardedRows s' (mbqcOriginalRosterGeometryCopies h i) :=
  Equiv.subtypeEquiv (finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i)))
    (fun r => not_congr (rangeSelected_geometry h s s' hs ⟨i,r⟩))

/-- The full local label for a retained copy follows its chronological
decoded word and the exact omitted rows. -/
def graphCopyClearLabel_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (s : A ↪ Rows p) (s' : A ↪ Rows q) (hs : ∀ a, mbqcOriginalRosterGeometryRows h (s a) = s' a)
    (i : Fin p.length) :
    r.GraphCopyClearLabel s i ≃ (r.transport h).GraphCopyClearLabel s' (mbqcOriginalRosterGeometryCopies h i) :=
  (Equiv.cast (r.copyRecord_geometry h i)).prodCongr
    (Equiv.arrowCongr (graphCopyDiscardedRows_geometry h s s' hs i) (Equiv.refl Bool))

theorem graphCopyClearLabelOf_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (s : A ↪ Rows p) (s' : A ↪ Rows q) (hs : ∀ a, mbqcOriginalRosterGeometryRows h (s a) = s' a)
    (d : MBQCOriginalDecodedWords r.width 0 r.count) (a : Drop s → Bool) (i : Fin p.length) :
    let t := r.transport h
    let j := mbqcOriginalRosterGeometryCopies h i
    let carry := mbqcOriginalTerminalDiscardedWordsEquiv (mbqcOriginalRosterGeometryRows h) s s' hs
    r.graphCopyClearLabel_geometry h s s' hs i (r.graphCopyClearLabelOf s d a i) =
      t.graphCopyClearLabelOf s' (cast (r.decodedWords_geometry h) d) (carry a) j := by
  intro t j carry
  apply Prod.ext
  · exact r.splitRecord_geometry h i d
  · let e := graphCopyDiscardedRows_geometry h s s' hs i
    funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    let atRow : Drop s := ⟨⟨i,x.val⟩,x.property⟩
    have hMap := mbqcOriginalTerminalDiscardedWordsEquiv_letter (mbqcOriginalRosterGeometryRows h) s s' hs a atRow (e x).property
    change a ⟨⟨i,(e.symm (e x)).val⟩,(e.symm (e x)).property⟩ =
      carry a ⟨⟨j,(e x).val⟩,(e x).property⟩
    rw [e.symm_apply_apply]
    exact hMap.symm

theorem graphCopyClearProjection_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (s : A ↪ Rows p) (s' : A ↪ Rows q) (hs : ∀ a, mbqcOriginalRosterGeometryRows h (s a) = s' a)
    (i : Fin p.length) (x : r.RecordedCopyBasis i) :
    let t := r.transport h
    let j := mbqcOriginalRosterGeometryCopies h i
    r.graphCopyClearLabel_geometry h s s' hs i (r.graphCopyClearProjection s i x) =
      t.graphCopyClearProjection s' j (r.recordedCopyBasis_geometry h i x) := by
  intro t j
  exact Prod.ext rfl rfl

/-- The probability budget on the retained real copies is invariant
under changes to all other preparation order choices. -/
theorem realPolarizedGraphMarginal_transport [DecidableEq J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (copies : J ≃ Fin p.length)
    (s : A ↪ Rows p) (s' : A ↪ Rows q) (hs : ∀ a, mbqcOriginalRosterGeometryRows h (s a) = s' a)
    (cols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cols' : ∀ j : Fin q.length, 0 < q[j].shape.columns)
    (retain : J → Prop)
    (hPlan : ∀ i : {i // retain i}, p[copies i.val] = q[mbqcOriginalRosterGeometryCopies h (copies i.val)])
    (hReal : ∀ i : {i // retain i}, p[copies i.val].shape.trapColor = none)
    (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
    (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hl : mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge)
    (hr : mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge)
    (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4) :
    let t := r.transport h
    let copies' := copies.trans (mbqcOriginalRosterGeometryCopies h)
    let L := copywisePolarizedVector support (fun k => r.copyVector cols l left (copies k))
      (fun k => r.copyVector cols b right (copies k)) phase
    let R := copywisePolarizedVector support (fun k => t.copyVector cols' l left' (copies' k))
      (fun k => t.copyVector cols' b right' (copies' k)) phase
    ∀ z : (i : {i // retain i}) → r.GraphCopyClearLabel s (copies i.val),
      graphCopyClearMarginal retain (fun i => r.graphCopyClearProjection s (copies i)) (fun i x => ‖(L i).ofLp x‖^2) z =
      graphCopyClearMarginal retain (fun i => t.graphCopyClearProjection s' (copies' i)) (fun i x => ‖(R i).ofLp x‖^2)
        (fun i => r.graphCopyClearLabel_geometry h s s' hs (copies i.val) (z i)) := by
  intro t copies' L R z
  exact graphCopyClearMarginal_transport retain (fun i => r.recordedCopyBasis_geometry h (copies i))
    (fun i => r.graphCopyClearLabel_geometry h s s' hs (copies i))
    (fun i => r.graphCopyClearProjection s (copies i)) (fun i => t.graphCopyClearProjection s' (copies' i))
    (fun i x => ‖(L i).ofLp x‖^2) (fun i x => ‖(R i).ofLp x‖^2)
    (fun i x => r.graphCopyClearProjection_geometry h s s' hs (copies i.val) x)
    (fun i x => congrArg (fun a : ℂ => ‖a‖^2) (r.realPolarizedCopyVector_localTransport h copies cols cols' i.val
      (hPlan i) (hReal i) left right left' right' hl hr l b support phase x)) z

end

end QSampVerif.MBQCOriginalRankedGraphRecord
