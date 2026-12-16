import Theorems.Lem_QSampVerif_ProtocolOriginalGraphFaultGeometry
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedSelectionTransport

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

private theorem rows_eq {p : List MBQCCopyPlan} (x y : Rows p)
    (hCopy : x.1.val = y.1.val) (hRow : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  obtain rfl := Fin.ext hCopy
  exact congrArg (Sigma.mk i) (Fin.ext hRow)

/-- Comparing the clear factor on one physical selected copy compares
its entire original leaf column at the same omitted clear word. -/
theorem originalRosterGraphRecordColumn_transport
    {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (h : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelected : ∀ a, mbqcOriginalRosterGeometryRows h (L.originalRosterTerminalByLeaf a) = R.originalRosterTerminalByLeaf a)
    (a : PreparationRosterLeaf d jobs)
    (hCopy : mbqcOriginalRosterGeometryCopies h (L.originalRosterLeafCopyEmbedding a) =
      R.originalRosterLeafCopyEmbedding a) :
    let p := Plans v d bits π jobs tapes
    let q := Plans v d bits π' jobs tapes'
    let i := L.originalRosterLeafCopyEmbedding a
    let j := R.originalRosterLeafCopyEmbedding a
    let hRows : p[i].shape.rows = q[j].shape.rows :=
      (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i)).trans
        (congrArg (fun a : Fin q.length => q[a].shape.rows) hCopy)
    let row := finCongr hRows
    let carry := mbqcOriginalTerminalDiscardedWordsEquiv (mbqcOriginalRosterGeometryRows h)
      L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf hSelected
    ∀ (f : ∀ i : Fin p.length, (Fin p[i].shape.rows → Bool) → ℂ)
      (g : ∀ i : Fin q.length, (Fin q[i].shape.rows → Bool) → ℂ)
      (z : Drop L.originalRosterTerminalByLeaf → Bool),
    (∀ x, f i x = g j (x ∘ row.symm)) →
    L.originalRosterGraphRecordColumns f z a.1 a.2 = R.originalRosterGraphRecordColumns g (carry z) a.1 a.2 := by
  obtain ⟨job,leaf⟩ := a
  intro p q i j hRows row carry f g z hFactor
  funext x
  let a : PreparationRosterLeaf d jobs := ⟨job,leaf⟩
  let bits (a' : Σ t : PreparationRosterLeaf d jobs, Fin (jobs[t.1].resourceRows v)) :=
    @dite Bool (a'.1 = a) (Classical.propDecidable _) (fun ha =>
      (PauliBinary.bitsEquiv (jobs[a.1].resourceRows v)).toFun x (ha ▸ a'.2)) (fun _ => false)
  let e := mbqcOriginalRosterGeometryRows h
  let left := mbqcOriginalTerminalMergedWord L.originalRosterTerminalByLeaf z bits
  let right := mbqcOriginalTerminalMergedWord R.originalRosterTerminalByLeaf (carry z) bits
  unfold originalRosterGraphRecordColumns mbqcOriginalSelectedLeafColumn
  change f i (fun r => left ⟨i,r⟩) = g j (fun r => right ⟨j,r⟩)
  refine (hFactor _).trans (congrArg (g j) ?_)
  funext r
  let x₀ : Rows p := ⟨i,row.symm r⟩
  let x₁ : Rows q := ⟨j,r⟩
  have hx : e x₀ = x₁ := rows_eq _ _ (congrArg Fin.val hCopy) rfl
  have hMerge := mbqcOriginalTerminalMergedWord_transport e L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf
    hSelected z bits
  have he := congrFun hMerge (e x₀)
  change left (e.symm (e x₀)) = right (e x₀) at he
  exact (congrArg left (e.symm_apply_apply x₀)).symm.trans (he.trans (congrArg right hx))

/-- A selected graph column depends only on its own copy factor and
the omitted clear rows of that copy. -/
theorem originalRosterGraphRecordColumn_local
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (a : PreparationRosterLeaf d jobs) :
    let p := Plans v d bits π jobs tapes
    let i := R.originalRosterLeafCopyEmbedding a
    let s := R.originalRosterTerminalByLeaf
    ∀ (f g : ∀ i : Fin p.length, (Fin p[i].shape.rows → Bool) → ℂ) (z z' : Drop s → Bool),
    f i = g i →
    (∀ (j : Fin p[i].shape.rows) (hj : (⟨i,j⟩ : Rows p) ∉ Set.range s), z ⟨⟨i,j⟩,hj⟩ = z' ⟨⟨i,j⟩,hj⟩) →
    R.originalRosterGraphRecordColumns f z a.1 a.2 = R.originalRosterGraphRecordColumns g z' a.1 a.2 := by
  obtain ⟨job,leaf⟩ := a
  intro p i s f g z z' hFactor hDiscard
  funext x
  let a : PreparationRosterLeaf d jobs := ⟨job,leaf⟩
  let bits (a' : Σ t : PreparationRosterLeaf d jobs, Fin (jobs[t.1].resourceRows v)) :=
    @dite Bool (a'.1 = a) (Classical.propDecidable _) (fun ha =>
      (PauliBinary.bitsEquiv (jobs[a.1].resourceRows v)).toFun x (ha ▸ a'.2)) (fun _ => false)
  let left := mbqcOriginalTerminalMergedWord s z bits
  let right := mbqcOriginalTerminalMergedWord s z' bits
  unfold originalRosterGraphRecordColumns mbqcOriginalSelectedLeafColumn
  change f i (fun j => left ⟨i,j⟩) = g i (fun j => right ⟨i,j⟩)
  rw [hFactor]
  apply congrArg (g i)
  funext j
  let E := mbqcOriginalTerminalSelectionBasis s Unit
  have hL := E.apply_symm_apply (z,bits,())
  have hR := E.apply_symm_apply (z',bits,())
  by_cases hj : (⟨i,j⟩ : Rows p) ∈ Set.range s
  · obtain ⟨b,hb⟩ := hj
    have l : left (s b) = bits b := congrFun (congrArg (fun t => t.2.1) hL) b
    have r : right (s b) = bits b := congrFun (congrArg (fun t => t.2.1) hR) b
    exact (congrArg left hb).symm.trans ((l.trans r.symm).trans (congrArg right hb))
  · let j' : Drop s := ⟨⟨i,j⟩,hj⟩
    exact (congrFun (congrArg Prod.fst hL) j').trans
      ((hDiscard j hj).trans (congrFun (congrArg Prod.fst hR) j').symm)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
