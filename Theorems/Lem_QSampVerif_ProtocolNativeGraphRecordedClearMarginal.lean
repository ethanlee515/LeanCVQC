import Theorems.Lem_QSampVerif_ProtocolNativeGraphClearMarginal

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {A J S : Type*} [Fintype A] [Fintype J] [Fintype S] [DecidableEq S]
  {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}

/-- The clear terminal coordinates on one copy that are omitted by the
literal selected leaf embedding. -/
abbrev GraphCopyDiscardedRows (selected : A ↪ Rows p) (i : Fin p.length) :=
  {j : Fin p[i].shape.rows // (⟨i,j⟩ : Rows p) ∉ Set.range selected}

/-- A selected copy's marginal keeps its private decoded replies and
its omitted clear rows. Its selected clear rows are summed in the weight. -/
abbrev GraphCopyClearLabel (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (selected : A ↪ Rows p) (i : Fin p.length) :=
  r.CopyRecord i × (GraphCopyDiscardedRows selected i → Bool)

def graphCopyClearProjection (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (selected : A ↪ Rows p) (i : Fin p.length) (b : r.RecordedCopyBasis i) :
    r.GraphCopyClearLabel selected i :=
  (b.1,fun j => b.2 j.val)

def graphCopyClearLabelOf (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (selected : A ↪ Rows p) (d : MBQCOriginalDecodedWords r.width 0 r.count)
    (a : Drop selected → Bool) (i : Fin p.length) : r.GraphCopyClearLabel selected i :=
  (r.splitRecord d i,fun j => a ⟨⟨i,j.val⟩,j.property⟩)

omit [Fintype A] in
private theorem terminalMergedWord_discarded (selected : A ↪ Rows p) (a : Drop selected → Bool)
    (y : A → Bool) (j : Drop selected) :
    mbqcOriginalTerminalMergedWord selected a y j.val = a j :=
  congrFun (congrArg Prod.fst ((mbqcOriginalTerminalSelectionBasis selected Unit).apply_symm_apply (a,y,()))) j

/-- The actual paired-record graph gates retain at most the local
marginal on any fixed group of original copies. -/
def RecordedTensorClearMarginalSpec
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (retained : J → Prop) : Prop :=
  let _ : Fintype (Drop selected) := Fintype.ofFinite _
  let _ : DecidableEq (Drop selected) := Classical.decEq _
  let label (d : MBQCOriginalDecodedWords r.width 0 r.count) (a : Drop selected → Bool) (i : J) :=
    r.graphCopyClearLabelOf selected d a (copies i)
  let mass (i : J) (x : r.RecordedCopyBasis (copies i)) := ‖(u i).ofLp x‖^2
  ∀ z : ∀ i : {i // retained i}, r.GraphCopyClearLabel selected (copies i.val),
    (∑ d : MBQCOriginalDecodedWords r.width 0 r.count, ∑ a : Drop selected → Bool,
      if ∀ i : {i // retained i}, label d a i.val = z i then r.recordedTensorGatedClearMass copies selected keep u d a else 0) ≤
      graphCopyClearMarginal retained (fun i => r.graphCopyClearProjection selected (copies i)) mass z

/-- Summing the omitted clear copy records inside the original gates
leaves a common marginal on the chosen physical copies. -/
theorem recordedTensorGatedClearMass_marginal_le
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1)
    (retained : J → Prop) :
    r.RecordedTensorClearMarginalSpec copies selected keep u retained := by
  delta RecordedTensorClearMarginalSpec
  intro _ _ label mass z
  let D := MBQCOriginalDecodedWords r.width 0 r.count
  let Z := Drop selected → Bool
  let W := Rows p → Bool
  let B := ∀ i : J, r.RecordedCopyBasis (copies i)
  let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
  let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
  let proj (i : J) := r.graphCopyClearProjection selected (copies i)
  let agree (d : D) (a : Z) := ∀ i : {i // retained i}, label d a i.val = z i
  let ψ (d : D) (a : Z) (y : A → Bool) := ∏ i, (u i).ofLp
    (r.splitRecord d (copies i),fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
  let f (b : B) := if ∀ i : {i // retained i}, proj i.val (b i.val) = z i then ∏ i, mass i (b i) else 0
  let flatten (x : D × W) : B := fun i => (r.splitRecord x.1 (copies i),fun j => x.2 ⟨copies i,j⟩)
  have hInj : Function.Injective flatten := by
    rintro ⟨d,x⟩ ⟨e,y⟩ h
    have same (i : Fin p.length) : (r.splitRecord d i,fun j => x ⟨i,j⟩) =
        (r.splitRecord e i,fun j => y ⟨i,j⟩) := by
      obtain ⟨j,rfl⟩ := copies.surjective i
      exact congrFun h j
    exact Prod.ext (r.splitRecord.injective (funext fun i => congrArg Prod.fst (same i)))
      (funext fun ⟨i,j⟩ => congrFun (congrArg Prod.snd (same i)) j)
  let flat : D × W ↪ B := ⟨flatten,hInj⟩
  let E : W ≃ Z × (A → Bool) := ((Equiv.prodUnique W Unit).symm.trans
    (mbqcOriginalTerminalSelectionBasis selected Unit)).trans ((Equiv.refl Z).prodCongr (Equiv.prodUnique (A → Bool) Unit))
  have eWord (a : Z) (y : A → Bool) : E.symm (a,y) = mbqcOriginalTerminalMergedWord selected a y := rfl
  have hGated (d : D) (a : Z) : r.recordedTensorGatedClearMass copies selected keep u d a ≤ bornWeight (ψ d a) := by
    change (if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then bornWeight (ψ d a) else 0 else 0) ≤ _
    have hNonneg : 0 ≤ bornWeight (ψ d a) := Finset.sum_nonneg fun x _ => sq_nonneg _
    split
    · split
      · exact le_rfl
      · exact hNonneg
    · exact hNonneg
  have hAt (d : D) (a : Z) (y : A → Bool) :
      f (flat (d,E.symm (a,y))) = if agree d a then ‖ψ d a y‖^2 else 0 := by
    have hLabel (i : J) : proj i (flat (d,E.symm (a,y)) i) = label d a i := by
      change (r.splitRecord d (copies i),fun j => E.symm (a,y) ⟨copies i,j.val⟩) = label d a i
      rw [eWord]
      exact Prod.ext rfl (funext fun j => terminalMergedWord_discarded selected a y ⟨⟨copies i,j.val⟩,j.property⟩)
    unfold f agree
    simp only [hLabel]
    congr 1
    simp only [ψ,norm_prod,← Finset.prod_pow]
    rfl
  have hNorm (i : J) : (∑ x, mass i x) ≤ 1 := by
    have h := PiLp.norm_sq_eq_of_L2 _ (u i)
    change ‖u i‖^2 = ∑ x, mass i x at h
    rw [← h]
    nlinarith [hu i,norm_nonneg (u i)]
  calc
    _ ≤ ∑ d : D, ∑ a : Z, if agree d a then bornWeight (ψ d a) else 0 := by
      refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun a _ => ?_
      by_cases h : agree d a
      · simpa only [agree,if_pos h] using hGated d a
      · simp only [agree,if_neg h,le_rfl]
    _ = ∑ d : D, ∑ fz : Z × (A → Bool), f (flat (d,E.symm fz)) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : agree d a
      · simp only [hAt,if_pos h,bornWeight]
      · simp only [hAt,if_neg h,Finset.sum_const_zero]
    _ = ∑ x : D × W, f (flat x) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun d _ => E.symm.sum_comp (fun w => f (flat (d,w)))
    _ ≤ ∑ x : B, f x := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
        unfold f
        split
        · exact Finset.prod_nonneg fun i _ => sq_nonneg _
        · exact le_rfl
    _ ≤ _ := graphCopyClearMarginal_fiber_le retained proj mass (fun _ _ => sq_nonneg _) hNorm z f
      (fun x => by
        by_cases h : ∀ i : {i // retained i}, proj i.val (x i.val) = z i
        · simp only [f,if_pos h,le_rfl]
        · simp only [f,if_neg h,le_rfl])

end

end QSampVerif.MBQCOriginalRankedGraphRecord
