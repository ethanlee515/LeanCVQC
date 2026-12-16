import Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZMarginalBudget
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZCommonColumns

set_option autoImplicit false
set_option maxHeartbeats 175000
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
private abbrev ResourceRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

variable {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
  {P : Prover} {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] {cap start : ℕ}
  {p : List MBQCCopyPlan}

private abbrev PL := Plans v d bits π jobs tapes
private abbrev PR := Plans v d bits π' jobs tapes'
variable (master : MBQCOriginalRankedGraphRecord P p S cap start)
variable (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
variable (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
variable (hL : p.map MBQCCopyPlan.dimensions = (PL (v := v) (d := d) (bits := bits) (π := π) (jobs := jobs) (tapes := tapes)).map MBQCCopyPlan.dimensions)
variable (hR : p.map MBQCCopyPlan.dimensions = (PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')).map MBQCCopyPlan.dimensions)
variable (selected : ResourceRows v d jobs ↪ Rows p)
variable (hsL : ∀ a, mbqcOriginalRosterGeometryRows hL (selected a) = L.originalRosterTerminalByLeaf a)
variable (hsR : ∀ a, mbqcOriginalRosterGeometryRows hR (selected a) = R.originalRosterTerminalByLeaf a)
variable (copies : J ≃ Fin p.length)

private abbrev refRecord := master.transport hL
private abbrev actualRecord := master.transport hR
private abbrev cross := hL.symm.trans hR
private abbrev refCopies := copies.trans (mbqcOriginalRosterGeometryCopies hL)
private abbrev actualCopies := copies.trans (mbqcOriginalRosterGeometryCopies hR)
private abbrev retainedIndex :=
  {i : J // refCopies hL copies i ∈ L.originalRosterGraphCCZCopies}

private theorem crossed_record : (refRecord master hL).transport (cross hL hR) = actualRecord master hR :=
  master.transport_trans hL (cross hL hR)

omit [Fintype J] [DecidableEq J] in
private theorem crossed_copies :
    (refCopies hL copies).trans (mbqcOriginalRosterGeometryCopies (cross hL hR)) = actualCopies hR copies := by
  apply Equiv.ext
  intro i
  exact Fin.ext rfl

private theorem rosterRows_ext {p' : List MBQCCopyPlan} {a b : Rows p'}
    (hCopy : a.1.val = b.1.val) (hRow : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  have h : a = b := Fin.ext hCopy
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hRow)

include hsL hsR in
private theorem crossed_selection (a : ResourceRows v d jobs) :
    mbqcOriginalRosterGeometryRows (cross hL hR) (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a := by
  rw [← hsL a,← hsR a]
  exact rosterRows_ext rfl rfl

omit [Fintype S] [DecidableEq S] in
/-- Coherent side charges on each actual roster agree across the
reference-to-actual chart when they come from the common master. -/
theorem originalRosterGraphCCZCharges_onCommonChart {q t : List MBQCCopyPlan} {n : ℕ}
    (geoL : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (geoR : p.map MBQCCopyPlan.dimensions = t.map MBQCCopyPlan.dimensions)
    (common : MBQCOriginalRosterCoherentSide n p S 0)
    (sideL : MBQCOriginalRosterCoherentSide n q S 0)
    (sideR : MBQCOriginalRosterCoherentSide n t S 0)
    (hChargeL : mbqcOriginalRosterGeometryCharacters geoL 0 common.charge = sideL.charge)
    (hChargeR : mbqcOriginalRosterGeometryCharacters geoR 0 common.charge = sideR.charge) :
    mbqcOriginalRosterGeometryCharacters (geoL.symm.trans geoR) 0 sideL.charge = sideR.charge := by
  let chartL := mbqcOriginalRosterGeometryCharacters geoL 0
  let chartR := mbqcOriginalRosterGeometryCharacters geoR 0
  let chart := mbqcOriginalRosterGeometryCharacters (geoL.symm.trans geoR) 0
  have hChart : chartL.trans chart = chartR := mbqcOriginalRosterGeometryCharacters_trans 0 geoL (geoL.symm.trans geoR)
  exact (congrArg chart hChargeL.symm).trans ((congrArg (fun e => e common.charge) hChart).trans hChargeR)

/-- The original target-side decoded and omitted clear rows determine a
label on the reference chart containing exactly the retained CCZ copies. -/
def originalRosterGraphCCZCommonLabel
    (decoded : MBQCOriginalDecodedWords (actualRecord master hR).width 0 (actualRecord master hR).count)
    (discarded : Drop R.originalRosterTerminalByLeaf → Bool)
    (i : retainedIndex L hL copies) :
    (refRecord master hL).GraphCopyClearLabel L.originalRosterTerminalByLeaf (refCopies hL copies i.val) :=
  let r := refRecord master hL
  let t := actualRecord master hR
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  let k := cross hL hR
  let e' := actualCopies hR copies
  let e := refCopies hL copies
  (r.graphCopyClearLabel_geometry k s s' (crossed_selection L R hL hR selected hsL hsR) (e i.val)).symm
    (cast (congrArg₂ (fun T j => T.GraphCopyClearLabel s' j) (crossed_record master hL hR).symm
      (congrArg (fun E => E i.val) (crossed_copies hL hR copies).symm))
      (t.graphCopyClearLabelOf s' decoded discarded (e' i.val)))

omit [Fintype J] [DecidableEq J] in
/-- Reconstruct a full reference decoded-and-discarded pair for a local
label from any actual row on the common master chart. -/
theorem originalRosterGraphCCZLabelReference_onCommonChart
    (decoded : MBQCOriginalDecodedWords (actualRecord master hR).width 0 (actualRecord master hR).count)
    (discarded : Drop R.originalRosterTerminalByLeaf → Bool) :
    ∃ dr : MBQCOriginalDecodedWords (refRecord master hL).width 0 (refRecord master hL).count,
      ∃ ar : Drop L.originalRosterTerminalByLeaf → Bool,
        (fun i : retainedIndex L hL copies => (refRecord master hL).graphCopyClearLabelOf
          L.originalRosterTerminalByLeaf dr ar (refCopies hL copies i.val)) =
        originalRosterGraphCCZCommonLabel master L R hL hR selected hsL hsR copies decoded discarded := by
  let r := refRecord master hL
  let e := refCopies hL copies
  let k := cross hL hR
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  let hs := crossed_selection L R hL hR selected hsL hsR
  have hLabel (t : MBQCOriginalRankedGraphRecord P (PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')) S cap start)
      (et : J ≃ Fin (PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')).length)
      (ht : r.transport k = t) (he : e.trans (mbqcOriginalRosterGeometryCopies k) = et)
      (d' : MBQCOriginalDecodedWords t.width 0 t.count) (a' : Drop s' → Bool) :
      ∃ d0 : MBQCOriginalDecodedWords r.width 0 r.count, ∃ a0 : Drop s → Bool,
        ∀ i : retainedIndex L hL copies,
          r.graphCopyClearLabelOf s d0 a0 (e i.val) =
            (r.graphCopyClearLabel_geometry k s s' hs (e i.val)).symm
              (cast (congrArg₂ (fun T j => T.GraphCopyClearLabel s' j) ht.symm
                (congrArg (fun E => E i.val) he.symm)) (t.graphCopyClearLabelOf s' d' a' (et i.val))) := by
    subst t et
    obtain ⟨d0,a0,h⟩ := originalRosterGraphCCZLabel_reference L R k hs r e d' a'
    exact ⟨d0,a0,fun i => h i.val⟩
  obtain ⟨d0,a0,h⟩ := hLabel _ _ (crossed_record master hL hR) (crossed_copies hL hR copies) decoded discarded
  exact ⟨d0,a0,funext h⟩

variable (hCode : π = π')
variable (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
variable (cp : ∀ i : Fin (PL (v := v) (d := d) (bits := bits) (π := π) (jobs := jobs) (tapes := tapes)).length,
  0 < (PL (v := v) (d := d) (bits := bits) (π := π) (jobs := jobs) (tapes := tapes))[i].shape.columns)
variable (cq : ∀ i : Fin (PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')).length,
  0 < (PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes'))[i].shape.columns)
variable (left right : MBQCOriginalRosterCoherentSide P.n (PL (v := v) (d := d) (bits := bits) (π := π) (jobs := jobs) (tapes := tapes)) S 0)
variable (left' right' : MBQCOriginalRosterCoherentSide P.n (PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')) S 0)
variable (hl : mbqcOriginalRosterGeometryCharacters (cross hL hR) 0 left.charge = left'.charge)
variable (hr : mbqcOriginalRosterGeometryCharacters (cross hL hR) 0 right.charge = right'.charge)
variable (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)

private abbrev refVector :=
  copywisePolarizedVector support (fun i => (refRecord master hL).copyVector cp l left (refCopies hL copies i))
    (fun i => (refRecord master hL).copyVector cp b right (refCopies hL copies i)) phase

private abbrev actualVector :=
  copywisePolarizedVector support (fun i => (actualRecord master hR).copyVector cq l left' (actualCopies hR copies i))
    (fun i => (actualRecord master hR).copyVector cq b right' (actualCopies hR copies i)) phase

include hCode hSelect hl hr in
/-- The sum of all admitted fine graph rows with a common retained
label is bounded by the same reference-roster CCZ budget. -/
theorem originalRosterGraphCCZBudget_onCommonChart
    (keep : NativeFramedOutcomes (actualRecord master hR).width (actualRecord master hR).accepts 0 (actualRecord master hR).count → Prop)
    (z : ∀ i : retainedIndex L hL copies, (refRecord master hL).GraphCopyClearLabel L.originalRosterTerminalByLeaf (refCopies hL copies i.val)) :
    let t := actualRecord master hR
    let e := actualCopies hR copies
    let u := refVector master hL copies cp left right l b support phase
    let u' := actualVector master hR copies cq left' right' l b support phase
    let _ : Fintype (Drop R.originalRosterTerminalByLeaf) := Fintype.ofFinite _
    let _ : DecidableEq (Drop R.originalRosterTerminalByLeaf) := Classical.decEq _
    (∑ dr : MBQCOriginalDecodedWords t.width 0 t.count, ∑ ar : Drop R.originalRosterTerminalByLeaf → Bool,
      if originalRosterGraphCCZCommonLabel master L R hL hR selected hsL hsR copies dr ar = z
      then t.recordedTensorGatedClearMass e R.originalRosterTerminalByLeaf keep u' dr ar else 0) ≤
      L.originalRosterGraphCCZBudget (refRecord master hL) (refCopies hL copies) u z := by
  exact originalRosterGraphCCZBudget_transport L R hCode (cross hL hR) hSelect (crossed_selection L R hL hR selected hsL hsR)
    (refRecord master hL) (refCopies hL copies) cp cq (actualRecord master hR) (actualCopies hR copies)
    left right left' right' hl hr l b support phase keep (crossed_record master hL hR) (crossed_copies hL hR copies) z

omit [Fintype J] in
include hCode hSelect hl hr in
/-- Once the actual and reference decoded-and-discarded rows give the
same retained label, their selected gated CCZ column agrees. -/
theorem originalRosterGraphCCZGatedColumn_onCommonChart
    (dl : MBQCOriginalDecodedWords (refRecord master hL).width 0 (refRecord master hL).count)
    (dr : MBQCOriginalDecodedWords (actualRecord master hR).width 0 (actualRecord master hR).count)
    (al : Drop L.originalRosterTerminalByLeaf → Bool) (ar : Drop R.originalRosterTerminalByLeaf → Bool)
    (hLabels : (fun i : retainedIndex L hL copies => (refRecord master hL).graphCopyClearLabelOf
      L.originalRosterTerminalByLeaf dl al (refCopies hL copies i.val)) =
        originalRosterGraphCCZCommonLabel master L R hL hR selected hsL hsR copies dr ar)
    (leaf : PreparationRosterLeaf d jobs) (hKind : jobs[leaf.1] = .ccz) :
    (L.originalRosterGraphGatedSliceProduct (refRecord master hL) (refCopies hL copies)
      (refVector master hL copies cp left right l b support phase) dl al).1 leaf.1 leaf.2 =
    (R.originalRosterGraphGatedSliceProduct (actualRecord master hR) (actualCopies hR copies)
      (actualVector master hR copies cq left' right' l b support phase) dr ar).1 leaf.1 leaf.2 := by
  let r := refRecord master hL
  let e := refCopies hL copies
  let k := cross hL hR
  let s := L.originalRosterTerminalByLeaf
  let s' := R.originalRosterTerminalByLeaf
  let hs := crossed_selection L R hL hR selected hsL hsR
  let u := refVector master hL copies cp left right l b support phase
  have hColumn (t : MBQCOriginalRankedGraphRecord P (PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')) S cap start)
      (et : J ≃ Fin (PR (v := v) (d := d) (bits := bits) (π' := π') (jobs := jobs) (tapes' := tapes')).length)
      (ht : r.transport k = t) (he : e.trans (mbqcOriginalRosterGeometryCopies k) = et)
      (d' : MBQCOriginalDecodedWords t.width 0 t.count) (a' : Drop s' → Bool)
      (hLocal : ∀ i : retainedIndex L hL copies,
        r.graphCopyClearLabelOf s dl al (e i.val) =
          (r.graphCopyClearLabel_geometry k s s' hs (e i.val)).symm
            (cast (congrArg₂ (fun T j => T.GraphCopyClearLabel s' j) ht.symm
              (congrArg (fun E => E i.val) he.symm)) (t.graphCopyClearLabelOf s' d' a' (et i.val)))) :
      let u' := copywisePolarizedVector support (fun i => t.copyVector cq l left' (et i))
        (fun i => t.copyVector cq b right' (et i)) phase
      (L.originalRosterGraphGatedSliceProduct r e u dl al).1 leaf.1 leaf.2 =
        (R.originalRosterGraphGatedSliceProduct t et u' d' a').1 leaf.1 leaf.2 := by
    subst t et
    exact originalRosterGraphCCZGatedColumn_onLocalLabel L R hCode k hSelect hs r e cp cq
      left right left' right' hl hr l b support phase dl d' al a' hLocal leaf hKind
  exact hColumn _ _ (crossed_record master hL hR) (crossed_copies hL hR copies) dr ar (fun i => congrFun hLabels i)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
