import Theorems.Lem_QSampVerif_ProtocolOriginalForestTargetOrderTape

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

/-- Convert the original preparation order field into one chronological
private control table per literal forest node. -/
def originalCCZForestChronologicalOrders {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C) :
    (OriginalForestOrderControl lam C → Bool) ≃ (Fin R.nodes → Order) :=
  let E := ((targetOriginalCCZRootEquiv R hJobs).prodCongr (Equiv.refl (CCZTreeNode (D lam C)))).trans R.literalForestNodeEquiv
  let K : OriginalForestOrderControl lam C ≃ Fin R.nodes × Fin 14 × Fin 3 :=
    (Equiv.prodAssoc _ _ _).symm.trans (E.prodCongr (Equiv.refl _))
  (Equiv.arrowCongr K (Equiv.refl Bool)).trans ((Equiv.curry _ _ _).trans
    (Equiv.arrowCongr (Equiv.refl _) (Equiv.curry _ _ _)))

theorem originalCCZForestChronologicalOrders_at {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (a : OriginalForestOrderControl lam C → Bool) (j : TargetCCZIndex lam C) (n : CCZTreeNode (D lam C))
    (i : Fin 14) (g : Fin 3) :
    R.originalCCZForestChronologicalOrders hJobs a (R.literalForestNodeEquiv (targetOriginalCCZRootEquiv R hJobs j,n)) i g =
      a (j,n,i,g) := by
  let E := ((targetOriginalCCZRootEquiv R hJobs).prodCongr (Equiv.refl (CCZTreeNode (D lam C)))).trans R.literalForestNodeEquiv
  let K : OriginalForestOrderControl lam C ≃ Fin R.nodes × Fin 14 × Fin 3 :=
    (Equiv.prodAssoc _ _ _).symm.trans (E.prodCongr (Equiv.refl _))
  change a (K.symm (K (j,n,i,g))) = _
  rw [K.symm_apply_apply]

private def orderWindowIndex {n k : ℕ} (hk : k < n) : Fin k ⊕ (Unit ⊕ Fin (n-(k+1))) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl (Fin k)) ((Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1))
    (Equiv.refl (Fin (n-(k+1))))).trans finSumFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))

/-- At any literal forest clock the prior, current, and future order
words are independent coordinates of the original uniform field. -/
def originalCCZForestOrderWindow {n k : ℕ} (hk : k < n) :
    (Fin n → Order) ≃ (Fin k → Order) × Order × (Fin (n-(k+1)) → Order) :=
  ((Equiv.arrowCongr (orderWindowIndex hk).symm (Equiv.refl Order)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.funUnique Unit Order) (Equiv.refl _))))

theorem originalCCZForestOrderWindow_past {n k : ℕ} (hk : k < n) (a : Fin n → Order) (i : Fin k) :
    (originalCCZForestOrderWindow hk a).1 i = a ⟨i.val,i.isLt.trans hk⟩ := by
  change a (orderWindowIndex hk (.inl i)) = _
  rfl

theorem originalCCZForestOrderWindow_current {n k : ℕ} (hk : k < n) (a : Fin n → Order) :
    (originalCCZForestOrderWindow hk a).2.1 = a ⟨k,hk⟩ := by
  change a (orderWindowIndex hk (.inr (.inl ()))) = _
  change a ⟨k+(0 : ℕ),_⟩ = _
  rfl

theorem originalCCZForestOrderWindow_future {n k : ℕ} (hk : k < n) (a : Fin n → Order) (i : Fin (n-(k+1))) :
    (originalCCZForestOrderWindow hk a).2.2 i = a ⟨k+1+i.val,by omega⟩ := by
  change a (orderWindowIndex hk (.inr (.inr i))) = _
  exact congrArg a (Fin.ext (Nat.add_assoc _ _ _).symm)

/-- Replacing the current control order preserves every earlier or
later chronological order coordinate. -/
theorem originalCCZForestOrderWindow_symm_eq_off_current {n k : ℕ} (hk : k < n)
    (p : Fin k → Order) (o o' : Order) (f : Fin (n-(k+1)) → Order)
    (i : Fin n) (hi : i.val ≠ k) :
    (originalCCZForestOrderWindow hk).symm (p,o,f) i = (originalCCZForestOrderWindow hk).symm (p,o',f) i := by
  let E := originalCCZForestOrderWindow hk
  by_cases hp : i.val < k
  · let a : Fin k := ⟨i.val,hp⟩
    have hf (u : Order) : E.symm (p,u,f) i = p a := by
      have h := originalCCZForestOrderWindow_past hk (E.symm (p,u,f)) a
      change (E (E.symm (p,u,f))).1 a = E.symm (p,u,f) i at h
      simpa only [E.apply_symm_apply] using h.symm
    exact (hf o).trans (hf o').symm

  · let a : Fin (n-(k+1)) := ⟨i.val-(k+1),by have := i.isLt; omega⟩
    have hIndex : (⟨k+1+a.val,by have := a.isLt; omega⟩ : Fin n) = i := by
      apply Fin.ext
      dsimp [a]
      omega
    have hf (u : Order) : E.symm (p,u,f) i = f a := by
      have h := originalCCZForestOrderWindow_future hk (E.symm (p,u,f)) a
      change (E (E.symm (p,u,f))).2.2 a = _ at h
      simpa only [E.apply_symm_apply,hIndex] using h.symm
    exact (hf o).trans (hf o').symm

/-- Altering one literal control order affects only the corresponding
job addresses in the original decoded preparation tape. -/
theorem originalCCZForestDecodedOrderWindow_eq_off_current {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (k : ℕ) (hk : k < R.nodes) (p : Fin k → Order) (o o' : Order) (f : Fin (R.nodes-(k+1)) → Order)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (j : Fin (protocolPreparationJobs lam C).length) :
    let address := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    let M := originalForestTargetDecodedOrderFields lam C
    let F (u : Order) := (R.originalCCZForestChronologicalOrders hJobs).symm ((originalCCZForestOrderWindow hk).symm (p,u,f))
    (∀ i g, j.val ≠ cczUseControlJob (firstNodeJob (R.rootAt address.1).before address.2) i g) →
    M.symm (F o,target,other) j = M.symm (F o',target,other) j := by
  intro address M F hOff
  apply originalForestTargetDecodedOrderFields_eq_at
  rintro ⟨a,n,i,g⟩ hAddr
  let E := R.originalCCZForestChronologicalOrders hJobs
  let r := R.literalForestNodeEquiv (targetOriginalCCZRootEquiv R hJobs a,n)
  have hr : r.val ≠ k := by
    intro hr
    have he : (targetOriginalCCZRootEquiv R hJobs a,n) = address :=
      R.literalForestNodeEquiv.injective ((Fin.ext hr).trans (R.literalForestNodeEquiv.apply_symm_apply _).symm)
    apply hOff i g
    have hCurrent := congrArg (fun q : Fin (cczRootJobIndices R.jobs).length × CCZTreeNode (D lam C) =>
      cczUseControlJob (firstNodeJob (R.rootAt q.1).before q.2) i g) he
    exact (congrArg Fin.val hAddr).symm.trans ((originalForestCCZOrderJob_native R hJobs a n i g).symm.trans hCurrent)
  have hValue (u : Order) : F u (a,n,i,g) = (originalCCZForestOrderWindow hk).symm (p,u,f) r i g := by
    have h := R.originalCCZForestChronologicalOrders_at hJobs (F u) a n i g
    change (E (E.symm ((originalCCZForestOrderWindow hk).symm (p,u,f)))) r i g = _ at h
    simpa only [E.apply_symm_apply] using h.symm
  rw [hValue,hValue,originalCCZForestOrderWindow_symm_eq_off_current hk p o o' f r hr]

/-- The reassembled current order field is exactly what the actual
controller reads at this chronological node. -/
theorem originalCCZForestDecodedOrderWindow_current {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (k : ℕ) (hk : k < R.nodes) (p : Fin k → Order) (o : Order) (f : Fin (R.nodes-(k+1)) → Order)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (i : Fin 14) (g : Fin 3) :
    let address := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    let M := originalForestTargetDecodedOrderFields lam C
    let F := (R.originalCCZForestChronologicalOrders hJobs).symm ((originalCCZForestOrderWindow hk).symm (p,o,f))
    (List.ofFn (M.symm (F,target,other))).getD
      (cczUseControlJob (firstNodeJob (R.rootAt address.1).before address.2) i g) false = o i g := by
  intro address M F
  let j := (targetOriginalCCZRootEquiv R hJobs).symm address.1
  let t := originalForestCCZOrderJob lam C (j,address.2,i,g)
  let coord := (originalCCZForestOrderWindow hk).symm (p,o,f)
  have hj : targetOriginalCCZRootEquiv R hJobs j = address.1 := (targetOriginalCCZRootEquiv R hJobs).apply_symm_apply _
  have ha := originalForestCCZOrderJob_native R hJobs j address.2 i g
  rw [hj] at ha
  rw [ha]
  change (List.ofFn (M.symm (F,target,other))).getD t.val false = _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact t.isLt),List.getElem_ofFn]
  have hKey := (originalForestTargetDecodedOrderFields_reads lam C (M.symm (F,target,other))).1 (j,address.2,i,g)
  rw [show originalForestTargetDecodedOrderFields lam C (M.symm (F,target,other)) = (F,target,other) from M.apply_symm_apply _] at hKey
  change F (j,address.2,i,g) = M.symm (F,target,other) t at hKey
  rw [← hKey]
  have hr : R.literalForestNodeEquiv (targetOriginalCCZRootEquiv R hJobs j,address.2) = ⟨k,hk⟩ := by
    rw [hj]
    exact R.literalForestNodeEquiv.apply_symm_apply _
  have hi := R.originalCCZForestChronologicalOrders_at hJobs F j address.2 i g
  rw [hr] at hi
  have hOrder : R.originalCCZForestChronologicalOrders hJobs F = coord := (R.originalCCZForestChronologicalOrders hJobs).apply_symm_apply _
  rw [hOrder] at hi
  have hCoord := originalCCZForestOrderWindow_current hk coord
  rw [show originalCCZForestOrderWindow hk coord = (p,o,f) from (originalCCZForestOrderWindow hk).apply_symm_apply _] at hCoord
  exact hi.symm.trans (congrFun (congrFun hCoord.symm i) g)
/-- The original finite tape mean over a literal window can retain an
arbitrary dependence on each of the three independent order fields. -/
theorem originalCCZForestOrderWindow_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {n k : ℕ} (hk : k < n) (read : (Fin k → Order) → Order → (Fin (n-(k+1)) → Order) → Y) :
    let E := originalCCZForestOrderWindow hk
    (Fintype.card (Fin n → Order) : ℂ)⁻¹ • ∑ a : Fin n → Order, read (E a).1 (E a).2.1 (E a).2.2 =
      ((Fintype.card Order : ℂ)⁻¹)^k • ∑ p : Fin k → Order,
        (Fintype.card Order : ℂ)⁻¹ • ∑ o : Order,
          (Fintype.card (Fin (n-(k+1)) → Order) : ℂ)⁻¹ • ∑ f, read p o f := by
  intro E
  let f (q : (Fin k → Order) × Order × (Fin (n-(k+1)) → Order)) := read q.1 q.2.1 q.2.2
  change (Fintype.card (Fin n → Order) : ℂ)⁻¹ • (∑ a : Fin n → Order, f (E a)) = _
  rw [E.sum_comp f,Fintype.card_congr E,Fintype.card_prod,Fintype.card_prod,Fintype.sum_prod_type]
  simp only [f,Nat.cast_mul,mul_inv,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow,smul_smul,Finset.smul_sum,
    Fintype.sum_prod_type]

/-- A fixed visible and clear prefix determines its recovered past
orders. The accepted weights can still depend on unopened orders.
Their pointwise order-independent envelope controls the current mean. -/
theorem originalCCZForestHighOrderEnvelope_le {H : Type*} [Fintype H] {n k : ℕ} (hk : k < n)
    (recover : H → (Fin k → Order)) (weight bound : H → ℝ)
    (actualWeight read : H → (Fin n → Order) → ℝ)
    (hWeight : ∀ h, 0 ≤ weight h)
    (hDom : ∀ h a, actualWeight h a ≤ weight h)
    (hRead : ∀ h a, 0 ≤ read h a)
    (hCurrent : ∀ (h : H) (f : Fin (n-(k+1)) → Order),
      (Fintype.card Order : ℝ)⁻¹ * ∑ o : Order,
        read h ((originalCCZForestOrderWindow hk).symm (recover h,o,f)) ≤ bound h) :
    (Fintype.card (Fin n → Order) : ℝ)⁻¹ * (∑ a : Fin n → Order, ∑ h : H,
      if (originalCCZForestOrderWindow hk a).1 = recover h then actualWeight h a * read h a else 0) ≤
      ((Fintype.card Order : ℝ)⁻¹)^k * ∑ h, weight h * bound h := by
  let E := originalCCZForestOrderWindow hk
  let T := Fin (n-(k+1)) → Order
  let r (h : H) (a : (Fin k → Order) × Order × T) := read h (E.symm a)
  let f (a : (Fin k → Order) × Order × T) := ∑ h : H,
    if a.1 = recover h then actualWeight h (E.symm a) * r h a else 0
  let c := (Fintype.card Order : ℝ)⁻¹
  let t := (Fintype.card T : ℝ)⁻¹
  have ht : t * (Fintype.card T : ℝ) = 1 := inv_mul_cancel₀ (by positivity : (Fintype.card T : ℝ) ≠ 0)
  have hSum : (∑ a : Fin n → Order, ∑ h : H,
      if (E a).1 = recover h then actualWeight h a * read h a else 0) = ∑ a, f a := by
    have he := E.sum_comp f
    simpa only [f,r,E.symm_apply_apply] using he
  have hCard : (Fintype.card (Fin n → Order) : ℝ)⁻¹ = c^k * t * c := by
    rw [Fintype.card_congr E,Fintype.card_prod,Fintype.card_prod]
    simp only [Nat.cast_mul,mul_inv,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow,c,t,T]
    ring
  have hTerm (h : H) (p : Fin k → Order) (o : Order) (a : T) :
      (if p = recover h then actualWeight h (E.symm (p,o,a)) * r h (p,o,a) else 0) ≤
        if p = recover h then weight h * r h (p,o,a) else 0 := by
    split
    · exact mul_le_mul_of_nonneg_right (hDom h _) (hRead h _)
    · exact le_rfl
  have hElim (h : H) (o : Order) (a : T) :
      (∑ p : Fin k → Order, if p = recover h then weight h * r h (p,o,a) else 0) =
        weight h * r h (recover h,o,a) := by simp
  calc
    _ = c^k * t * c * ∑ p : Fin k → Order, ∑ o : Order, ∑ a : T, ∑ h : H,
          if p = recover h then actualWeight h (E.symm (p,o,a)) * r h (p,o,a) else 0 := by
      rw [hCard,hSum]
      simp only [f,Fintype.sum_prod_type]
    _ ≤ c^k * t * c * ∑ p : Fin k → Order, ∑ o : Order, ∑ a : T, ∑ h : H,
          if p = recover h then weight h * r h (p,o,a) else 0 := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [c,t]; positivity)
      exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun h _ => hTerm h p o a
    _ = c^k * (t * ∑ a : T, ∑ h : H, weight h * (c * ∑ o : Order, r h (recover h,o,a))) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Order)))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Order))),hElim]
      rw [Finset.sum_comm (s := (Finset.univ : Finset Order))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Order)),← Finset.mul_sum]
      have hf : (∑ a : T, ∑ h : H, weight h * (c * ∑ o : Order, r h (recover h,o,a))) =
          c * (∑ a : T, ∑ h : H, weight h * ∑ o : Order, r h (recover h,o,a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => mul_left_comm _ _ _
      rw [hf]
      ring
    _ ≤ c^k * (t * ∑ _ : T, ∑ h : H, weight h * bound h) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
      apply mul_le_mul_of_nonneg_left _ (by dsimp [t]; positivity)
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (hCurrent h a) (hWeight h)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc t,ht,one_mul,c]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
