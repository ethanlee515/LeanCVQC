import Theorems.Lem_QSampVerif_ProtocolCCZPublicCommands

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev UseLabels := Fin 14 → UseDecodedRecord

/-- For fixed original decoded use reports, the actual ordered member
choices are a permutation of the independent original control bits. -/
def originalNodeSelectedOrderEquiv (b : UseLabels) : Equiv.Perm Order where
  toFun o i := orderedNativeUseMembers (useDecodedBit (b i).2.2) (o i)
  invFun u i := orderedNativeUseMembers (useDecodedBit (b i).2.2) (u i)
  left_inv o := by
    funext i g
    change xor (useDecodedBit (b i).2.2 g) (xor (useDecodedBit (b i).2.2 g) (o i g)) = o i g
    cases useDecodedBit (b i).2.2 g <;> cases o i g <;> rfl
  right_inv u := by
    funext i g
    change xor (useDecodedBit (b i).2.2 g) (xor (useDecodedBit (b i).2.2 g) (u i g)) = u i g
    cases useDecodedBit (b i).2.2 g <;> cases u i g <;> rfl

theorem originalNodeSelectedOrderEquiv_match (b : UseLabels) (u : Order) :
    ∀ i, u i = orderedNativeUseMembers (useDecodedBit (b i).2.2) ((originalNodeSelectedOrderEquiv b).symm u i) := by
  intro i
  exact congrFun ((originalNodeSelectedOrderEquiv b).apply_symm_apply u).symm i

theorem originalNodeSelectedOrderEquiv_iff (b : UseLabels) (u o : Order) :
    (∀ i, u i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (o i)) ↔
      o = (originalNodeSelectedOrderEquiv b).symm u := by
  constructor
  · intro h
    exact (originalNodeSelectedOrderEquiv b).eq_symm_apply.mpr (funext h).symm
  · rintro rfl
    exact originalNodeSelectedOrderEquiv_match b u

private theorem originalNodeSelectedOrder_sum {B Y : Type*} [Fintype B] [AddCommMonoid Y]
    (labels : B → UseLabels) (read : Order → B → Order → Y) :
    (∑ o : Order, ∑ u : Order, ∑ b : B,
      (if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0)) =
      ∑ u : Order, ∑ b : B, read u b ((originalNodeSelectedOrderEquiv (labels b)).symm u) := by
  let E (b : B) := originalNodeSelectedOrderEquiv (labels b)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [originalNodeSelectedOrderEquiv_iff]
  exact (Finset.sum_eq_single_of_mem ((E b).symm u) (Finset.mem_univ _)
    (f := fun o => if o = (E b).symm u then read u b o else 0)
    (fun o _ ho => if_neg ho)).trans (if_pos rfl)

/-- Keep the physical selection in the outer index and substitute the
unique compatible original order in every decoded refinement. Any
inherited weights may depend on that original private order. -/
theorem originalNodeSelectedOrder_average {B Y : Type*} [Fintype B] [AddCommMonoid Y] [Module ℂ Y]
    (labels : B → UseLabels) (read : Order → B → Order → Y) :
    (Fintype.card Order : ℂ)⁻¹ • ∑ o : Order, ∑ u : Order, ∑ b : B,
      (if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0) =
      (Fintype.card Order : ℂ)⁻¹ • ∑ u : Order, ∑ b : B, read u b ((originalNodeSelectedOrderEquiv (labels b)).symm u) :=
  congrArg ((_ : ℂ) • ·) (originalNodeSelectedOrder_sum labels read)

/-- A bound independent of the current private order is charged at the
uniform rate for each actual public member choice. -/
theorem originalNodeSelectedOrder_mean_le {B : Type*} [Fintype B] (labels : B → UseLabels)
    (read : Order → B → Order → ℝ) (charge : Order → B → ℝ)
    (hCharge : ∀ u b o, read u b o ≤ charge u b) :
    (Fintype.card Order : ℝ)⁻¹ * (∑ o : Order, ∑ u : Order, ∑ b : B,
      if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0) ≤
      (Fintype.card Order : ℝ)⁻¹ * ∑ u : Order, ∑ b : B, charge u b := by
  rw [originalNodeSelectedOrder_sum labels read]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun b _ => hCharge u b _

/-- At a fixed disclosed member, each strict decoded term contributes
on exactly one current order sample. -/
theorem originalNodeFixedMember_orderMean_le {B : Type*} [Fintype B] (labels : B → UseLabels)
    (member : Order) (read : B → Order → ℝ) (charge : B → ℝ)
    (hCharge : ∀ b o, read b o ≤ charge b) :
    (Fintype.card Order : ℝ)⁻¹ * (∑ o : Order, ∑ b : B,
      if ∀ i, member i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read b o else 0) ≤
      (Fintype.card Order : ℝ)⁻¹ * ∑ b : B, charge b := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [originalNodeSelectedOrderEquiv_iff]
  let o := (originalNodeSelectedOrderEquiv (labels b)).symm member
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun t _ ht => if_neg ht),if_pos rfl]
  exact hCharge b o

/-- A complete strict clear refinement fixes exactly one original
private order per executed node. The uniform cost of a fixed disclosed
member history is the product of those independent probabilities. -/
theorem originalForestSelectedOrder_mean {K Y : Type*} [Fintype K] [DecidableEq K] [AddCommMonoid Y] [Module ℂ Y]
    (labels : K → UseLabels) (member : K → Order) (read : (K → Order) → Y) :
    let selected (i : K) := (originalNodeSelectedOrderEquiv (labels i)).symm (member i)
    ((Fintype.card Order : ℂ)⁻¹)^(Fintype.card K) • read selected =
      (Fintype.card (K → Order) : ℂ)⁻¹ • ∑ order : K → Order,
        if ∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (labels i j).2.2) (order i j)
          then read order else 0 := by
  intro selected
  have hOrder (o : K → Order) :
      (∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (labels i j).2.2) (o i j)) ↔ o = selected := by
    constructor
    · intro h
      exact funext fun i => (originalNodeSelectedOrderEquiv (labels i)).eq_symm_apply.mpr (funext (h i)).symm
    · rintro rfl i
      exact originalNodeSelectedOrderEquiv_match (labels i) (member i)
  have hsum : (∑ o : K → Order, if o = selected then read o else 0) = read selected :=
    (Finset.sum_eq_single_of_mem selected (Finset.mem_univ _)
      (f := fun o => if o = selected then read o else 0) (fun o _ ho => if_neg ho)).trans (if_pos rfl)
  have hcard : (Fintype.card (K → Order) : ℂ)⁻¹ =
      ((Fintype.card Order : ℂ)⁻¹)^(Fintype.card K) := by
    rw [show Fintype.card (K → Order) = (Fintype.card Order)^(Fintype.card K) from Fintype.card_fun]
    rw [Nat.cast_pow,inv_pow]
  have hselect : (∑ o : K → Order,
      if ∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (labels i j).2.2) (o i j)
        then read o else 0) = read selected := by
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) hsum
    exact if_congr (hOrder o) rfl rfl
  rw [hselect,hcard]

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
