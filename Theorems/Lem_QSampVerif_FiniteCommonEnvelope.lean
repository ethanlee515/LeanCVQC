import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators Classical

private theorem productMeasure_coordinate {I A R : Type*}
    [Fintype I] [Fintype A] [CommSemiring R] (p : I → A → R)
    (hp : ∀ i, ∑ a, p i a = 1) (i : I) (f : A → R) :
    (∑ x : I → A, (∏ j, p j (x j)) * f (x i)) = ∑ a, p i a * f a := by
  classical
  let q : I → A → R := Function.update p i (fun a => p i a * f a)
  have hProd (x : I → A) : (∏ j, q j (x j)) = (∏ j, p j (x j)) * f (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (x j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => p j (x j)) (Finset.mem_univ i)]
    have hOff : (∏ j ∈ Finset.univ.erase i, q j (x j)) =
        ∏ j ∈ Finset.univ.erase i, p j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      dsimp only [q]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hOff]
    simp only [q,Function.update_self]
    ac_rfl
  have hSum : (∏ j ∈ Finset.univ.erase i, ∑ a, q j a) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    dsimp only [q]
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),hp]
  calc
    _ = ∑ x : I → A, ∏ j, q j (x j) := Finset.sum_congr rfl fun x _ => (hProd x).symm
    _ = ∏ j, ∑ a, q j a := (Fintype.prod_sum q).symm
    _ = _ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ a, q j a) (Finset.mem_univ i),
        hSum,mul_one]
      simp only [q,Function.update_self]

/-- A common mass budget for finitely many subdistributions can be refined into
the law of a table with one entry for each subdistribution. Looking up an
entry recovers its original mass, with `none` accounting for the unused budget. -/
theorem finiteCommonEnvelope_joint {I A : Type*} [Fintype I] [Fintype A]
    (budget : ℝ) (weight : I → A → ℝ) (hBudget : 0 ≤ budget)
    (hWeight : ∀ i a, 0 ≤ weight i a) (hSum : ∀ i, ∑ a, weight i a ≤ budget) :
    ∃ joint : (I → Option A) → ℝ, (∀ x, 0 ≤ joint x) ∧ (∑ x, joint x) = budget ∧
      ∀ i (f : A → ℂ),
        (∑ x, (joint x : ℂ) * ((x i).elim 0 f)) = ∑ a, (weight i a : ℂ) * f a := by
  classical
  rcases hBudget.eq_or_lt with hZero | hPos
  · have hEach (i : I) (a : A) : weight i a = 0 := by
      apply le_antisymm ?_ (hWeight i a)
      have hle := Finset.single_le_sum (f := weight i) (fun b _ => hWeight i b) (Finset.mem_univ a)
      exact hle.trans ((hSum i).trans_eq hZero.symm)
    exact ⟨fun _ => 0,fun _ => le_rfl,by simp [← hZero],fun i f => by simp [hEach]⟩
  · let p (i : I) (a : Option A) : ℝ := a.elim (1 - (∑ b, weight i b) / budget)
      (fun b => weight i b / budget)
    have hp (i : I) (a : Option A) : 0 ≤ p i a := by
      cases a with
      | none => exact sub_nonneg.mpr ((div_le_one hPos).2 (hSum i))
      | some a => exact div_nonneg (hWeight i a) hBudget
    have hpSum (i : I) : ∑ a, p i a = 1 := by
      simp only [Fintype.sum_option,p,Option.elim_none,Option.elim_some,← Finset.sum_div]
      ring
    let joint (x : I → Option A) := budget * ∏ j, p j (x j)
    refine ⟨joint,fun x => mul_nonneg hBudget (Finset.prod_nonneg fun j _ => hp j (x j)),?_,?_⟩
    · simp only [joint,← Finset.mul_sum,← Fintype.prod_sum p,hpSum,Finset.prod_const_one,mul_one]
    · intro i f
      let pc (j : I) (a : Option A) := (p j a : ℂ)
      have hpc (j : I) : ∑ a, pc j a = 1 := by
        rw [show (∑ a, pc j a) = ((∑ a, p j a : ℝ) : ℂ) by push_cast; rfl,hpSum,Complex.ofReal_one]
      change (∑ x : I → Option A, (joint x : ℂ) * (x i).elim 0 f) = _
      calc
        _ = (budget : ℂ) * (∑ x : I → Option A, (∏ j, pc j (x j)) * (x i).elim 0 f) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          simp only [joint,pc,Complex.ofReal_mul,Complex.ofReal_prod,mul_assoc]
        _ = (budget : ℂ) * (∑ a, pc i a * a.elim 0 f) :=
          congrArg ((budget : ℂ) * ·) (productMeasure_coordinate pc hpc i (fun a => a.elim 0 f))
        _ = _ := by
          simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,mul_zero,zero_add,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          simp only [pc,p,Option.elim_some,Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _
            (Complex.ofReal_ne_zero.mpr hPos.ne')]

/-- Refine each common label by a table of actual rows. An observation at a
fixed table coordinate then has the original law of its rows and labels. -/
theorem finiteCommonEnvelope_refine {I A H : Type*} [Fintype I] [Fintype A] [Fintype H]
    (label : I → A → H) (budget : H → ℝ) (weight : I → A → ℝ) (hBudget : ∀ h, 0 ≤ budget h)
    (hWeight : ∀ i a, 0 ≤ weight i a)
    (hSum : ∀ i h, (∑ a, if label i a = h then weight i a else 0) ≤ budget h) :
    ∃ joint : H × (I → Option A) → ℝ, (∀ x, 0 ≤ joint x) ∧ (∑ x, joint x) = ∑ h, budget h ∧
      ∀ i (f : H → A → ℂ),
        (∑ x, (joint x : ℂ) * ((x.2 i).elim 0 (f x.1))) =
          ∑ a, (weight i a : ℂ) * f (label i a) a := by
  classical
  let w (h : H) (i : I) (a : A) := if label i a = h then weight i a else 0
  have hw (h : H) (i : I) (a : A) : 0 ≤ w h i a := by
    by_cases ha : label i a = h <;> simp [w,ha,hWeight]
  choose J hJPos hJSum hJRead using fun h =>
    finiteCommonEnvelope_joint (budget h) (w h) (hBudget h) (hw h) (fun i => hSum i h)
  refine ⟨fun x => J x.1 x.2,fun x => hJPos x.1 x.2,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ => hJSum h
  · intro i f
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ h, ∑ a, (w h i a : ℂ) * f h a := Finset.sum_congr rfl fun h _ => hJRead h i (f h)
      _ = ∑ a, ∑ h, (w h i a : ℂ) * f h a := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [w,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,Finset.sum_ite_eq]
        simp

/-- A product table carries each admitted row's unweighted reader with a
common table weight. An unmatched label or a rejected row has no reader. -/
theorem finiteCommonEnvelope_optional {I A H : Type*} [Fintype I] [Fintype A] [Fintype H]
    {F : I → Type*} (row : ∀ i, A → Option (F i))
    (label : I → A → H) (budget : H → ℝ) (mass : I → A → ℝ) (weight : ∀ i, F i → ℝ)
    (hBudget : ∀ h, 0 ≤ budget h) (hMass : ∀ i a, 0 ≤ mass i a)
    (hWeight : ∀ i a f, row i a = some f → 0 ≤ weight i f ∧ weight i f ≤ mass i a)
    (hSum : ∀ i h, (∑ a, if label i a = h then mass i a else 0) ≤ budget h) :
    let chosen (i : I) (x : H × (I → Option A)) := (x.2 i).bind
      (fun a => if label i a = x.1 then row i a else none)
    ∃ joint : H × (I → Option A) → ℝ,
      (∀ x, 0 ≤ joint x) ∧ (∑ x, joint x) = ∑ h, budget h ∧
      ∀ i (read : F i → ℂ),
        (∑ x, (joint x : ℂ) * (chosen i x).elim 0 read) =
          ∑ a, (row i a).elim 0 (fun f => (weight i f : ℂ) * read f) := by
  classical
  intro chosen
  let w (i : I) (a : A) := (row i a).elim 0 (weight i)
  have hw (i : I) (a : A) : 0 ≤ w i a ∧ w i a ≤ mass i a := by
    unfold w
    cases hr : row i a with
    | none => exact ⟨le_rfl,hMass i a⟩
    | some f => exact hWeight i a f hr
  have hW (i : I) (h : H) : (∑ a, if label i a = h then w i a else 0) ≤ budget h := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans (hSum i h)
    by_cases ha : label i a = h
    · simpa only [if_pos ha] using (hw i a).2
    · simp only [if_neg ha,le_rfl]
  obtain ⟨joint,hPos,hTotal,hMean⟩ := finiteCommonEnvelope_refine label budget w hBudget
    (fun i a => (hw i a).1) hW
  refine ⟨joint,hPos,hTotal,?_⟩
  intro i read
  let f (h : H) (a : A) := if label i a = h then (row i a).elim 0 read else 0
  calc
    _ = ∑ x, (joint x : ℂ) * (x.2 i).elim 0 (f x.1) := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      cases ha : x.2 i with
      | none => simp only [chosen,ha,Option.bind_none,Option.elim_none]
      | some a =>
        by_cases hb : label i a = x.1
        · simp only [chosen,ha,f,Option.bind_some,Option.elim_some,if_pos hb]
        · simp only [chosen,ha,f,Option.bind_some,Option.elim_some,Option.elim_none,if_neg hb]
    _ = ∑ a, (w i a : ℂ) * f (label i a) a := hMean i f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      cases hr : row i a <;> simp only [f,w,hr,if_pos rfl,Option.elim_none,Option.elim_some,Complex.ofReal_zero,zero_mul]

end QSampVerif
