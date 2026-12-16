import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleState
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeOrderMean

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Roots R → Fin (14^depth) → Bool
private abbrev Clear {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :=
  Roots R → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev UseLabels := Fin 14 → UseDecodedRecord
private abbrev Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient : ℕ} {R : NativeCCZRun v depth ambient} {P : Prover}

/-- The exact clear-state calculation in a visible cell uses the
canonical literal fields of the selected physical chart. -/
def originalCCZForestVisibleFields
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    NativePacketPathFields P.n :=
  let (j,node) := R.literalForestNodeEquiv.symm ⟨k,hk⟩
  let member := currentMember R state.member j node cell.2.1
  let clock := start+k*Rounds
  let Q := (R.rootAt j).layout
  let command := Q.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports cap
  NativePacketPathFields.adaptive P command clock Rounds cell.1 state.prior

variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : Leaf R)
variable (initial : R.OriginalCCZForestVisibleState P)

private abbrev state (k : ℕ) (p : Visible v P start k) :=
  originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
private abbrev fields (k : ℕ) (p : Visible v P start k) (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes) :=
  originalCCZForestVisibleFields split tracks start gates reports cap k hk (state split tracks start gates reports cap leaf initial k p) a
private abbrev address (k : ℕ) (hk : k < R.nodes) := R.literalForestNodeEquiv.symm ⟨k,hk⟩
private abbrev bad (k : ℕ) (hk : k < R.nodes) :=
  R.originalCCZNodeBadIndex leaf (address (R := R) k hk).1 (address (R := R) k hk).2
private abbrev raw (F : NativePacketPathFields P.n) := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)

/-- The hidden history uses the exact original dependent refinement
index at each visible reply and code. It keeps the chosen decoded
records, which determine the consumed private order. -/
def OriginalCCZForestHiddenPrefix (π : Code v) (H : Type) :
    (k : ℕ) → Visible v P start k → Type
  | 0, () => H
  | k+1, (p,a) =>
    (OriginalCCZForestHiddenPrefix π H k p) ×
      (if hk : k < R.nodes then
        let F := fields split tracks start gates reports cap leaf initial k p a hk
        OriginalCCZNodeRefinement split tracks π cap F (raw (v := v) cap F) (bad leaf k hk)
      else Unit)

noncomputable instance (π : Code v) (H : Type) [Fintype H] (k : ℕ) (p : Visible v P start k) :
    Fintype (OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p) := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact inferInstanceAs (Fintype H)
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    haveI : Fintype (OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p) := ih p
    unfold OriginalCCZForestHiddenPrefix
    split <;> infer_instance

private def chosenRefinement (π : Code v) (H : Type) (k : ℕ) (p : Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a)) :
    OriginalCCZNodeRefinement split tracks π cap (fields split tracks start gates reports cap leaf initial k p a hk)
      (raw (v := v) cap (fields split tracks start gates reports cap leaf initial k p a hk)) (bad leaf k hk) :=
  cast (dif_pos hk) z.2

/-- A hidden trajectory carries its unit clear forest by updating only
the current tree's newly retained parent. -/
def originalCCZForestHiddenClear (π : Code v) (H : Type) (base : H → Clear R)
    (fallback : RegisterBasis v 3 → ℂ) :
    (k : ℕ) → (p : Visible v P start k) →
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p → Clear R
  | 0, (), z => base z
  | k+1, (p,a), z =>
    let prev := originalCCZForestHiddenClear π H base fallback k p z.1
    if hk : k < R.nodes then
      let F := fields split tracks start gates reports cap leaf initial k p a hk
      let (j,node) := address (R := R) k hk
      let keep := chosenRefinement split tracks start gates reports cap leaf initial π H k p a hk z
      let parent := originalCCZNodeRefinementParent split tracks π cap F (raw (v := v) cap F)
        a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (fun i => prev j (node.childSource i)) fallback keep
      Function.update prev j (Function.update (prev j) (.inr node) parent)
    else prev

/-- For every admitted-length visible history the original strict
clear updates preserve normalized live columns and exact ideal
columns on the unflagged children. -/
theorem originalCCZForestHiddenClear_invariant (H : Type) (base : H → Clear R)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h))
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (k : ℕ) (hk : k ≤ R.nodes) (p : Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    R.OriginalCCZForestClearInvariant leaf k
      (originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z) := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact hBase z
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    have h : k < R.nodes := hk
    let i := address (R := R) k h
    let F := fields split tracks start gates reports cap leaf initial k p a h
    let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z.1
    let next := chosenRefinement split tracks start gates reports cap leaf initial R.π H k p a h z
    have hr : (R.literalForestNodeEquiv (i.1,i.2)).val = k := by
      change (R.literalForestNodeEquiv i).val = k
      exact congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,h⟩)
    have hPrev : R.OriginalCCZForestClearInvariant leaf (R.literalForestNodeEquiv (i.1,i.2)).val prev := hr.symm ▸ ih h.le p z.1
    have hh := R.originalCCZNodeRefinement_invariant leaf prev i.1 i.2 hPrev split tracks cap F
      a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 fallback hFallback next
    rw [hr] at hh
    simpa only [originalCCZForestHiddenClear,dif_pos h] using hh

/-- The strict original refinement determines the one private order
compatible with both its decoded use labels and the visible members. -/
def originalCCZForestHiddenOrder (H : Type) (k : ℕ) (hk : k < R.nodes) (p : Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)) : Order :=
  let h := chosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z
  (originalNodeSelectedOrderEquiv (originalCCZNodeRefinementLabels (bad := bad leaf k hk) h).1).symm a.2.1

/-- The raw-width guards retained by the exact selected Pauli read. -/
def originalCCZForestVisibleWidth {n : ℕ} (v : ℕ) (F : NativePacketPathFields n) (cap : ℕ) : Prop :=
  ((∀ i : Fin (14*10), nativeUseLayerGroupWidth v i ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw i)).take cap).length) ∧
    36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length) ∧
  (∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take cap).length)

/-- The final original Bell reply has positive width, so a complete
guarded node requires all its literal prover steps. -/
theorem originalCCZForestVisibleWidth_length (v : ℕ) (P : Prover) (send : Transcript → Str) (clock cap : ℕ)
    (reply : Path P clock Rounds) (prior : Transcript)
    (h : originalCCZForestVisibleWidth v (NativePacketPathFields.adaptive P send clock Rounds reply prior) cap) :
    clock+154 ≤ P.steps.length := by
  let F := NativePacketPathFields.adaptive P send clock Rounds reply prior
  let last : Fin 11 := ⟨10,by decide⟩
  have hLast := h.2 last
  have hWidth : 2*(3*7^v) ≤ (F.step 153).outW.length := by
    have hLen : ((List.ofFn (F.raw 153)).take cap).length ≤ (F.step 153).outW.length := by
      rw [List.length_take,List.length_ofFn]
      exact min_le_right _ _
    exact (show 2*(3*7^v) ≤ ((List.ofFn (F.raw 153)).take cap).length from hLast).trans hLen
  have hStep : 0 < (F.step 153).outW.length := (by positivity : 0 < 2*(3*7^v)).trans_le hWidth
  by_contra hn
  have hMissing : P.steps[clock+153]? = none := List.getElem?_eq_none (by omega)
  dsimp only [F] at hStep
  rw [NativePacketPathFields.adaptive_step P send clock Rounds reply prior 153 (by decide : 153 < Rounds),hMissing] at hStep
  exact Nat.lt_irrefl 0 hStep

/-- The strict clear weight uses the same normalized original parent
as its selected low readout. The public selector is kept in a separate
guard, so that it can be averaged against the original order tape. -/
def originalCCZForestHiddenLowWeight (H : Type) (base : H → Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (k : ℕ) (hk : k < R.nodes) (p : Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (z : OriginalCCZNodeRefinement split tracks R.π cap (fields split tracks start gates reports cap leaf initial k p a hk)
      (raw (v := v) cap (fields split tracks start gates reports cap leaf initial k p a hk)) (bad leaf k hk)) : ℝ :=
  let F := fields split tracks start gates reports cap leaf initial k p a hk
  let i := address (R := R) k hk
  let clear := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p h
  let q := a.2.2.1
  let s := a.2.2.2.1
  let d := a.2.2.2.2.1
  if originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split q s d (bad leaf k hk) then
    originalCCZNodeRefinementWeight split tracks R.π cap F (raw (v := v) cap F) q s d (fun r => clear i.1 (i.2.childSource r))
      (fun _ => True) z
  else 0

theorem originalCCZForestHiddenLowWeight_subprobability (H : Type) (base : H → Clear R)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h))
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (k : ℕ) (hk : k < R.nodes) (p : Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    let F := fields split tracks start gates reports cap leaf initial k p a hk
    let W (z : OriginalCCZNodeRefinement split tracks R.π cap F (raw (v := v) cap F) (bad leaf k hk)) :=
      originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a h z
    (∀ z, 0 ≤ W z) ∧ (∑ z : OriginalCCZNodeRefinement split tracks R.π cap F (raw (v := v) cap F) (bad leaf k hk), W z) ≤ 1 := by
  intro F W
  let i := address (R := R) k hk
  let clear := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p h
  have hr : (R.literalForestNodeEquiv (i.1,i.2)).val = k :=
    congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,hk⟩)
  have inv : R.OriginalCCZForestClearInvariant leaf (R.literalForestNodeEquiv (i.1,i.2)).val clear := hr.symm ▸
    originalCCZForestHiddenClear_invariant split tracks start gates reports cap leaf initial H base hBase fallback hFallback k hk.le p h
  have hc (r : Fin 14) : nativePlainMass (clear i.1 (i.2.childSource r)) = 1 :=
    (R.originalCCZForestClearInvariant_child leaf clear i.1 i.2 inv r).1
  have hW := originalCCZNodeRefinementWeight_subprobability split tracks R.π cap F (raw (v := v) cap F)
    a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (fun r => clear i.1 (i.2.childSource r)) hc (fun _ => True) (bad leaf k hk)
  by_cases hs : originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (bad leaf k hk)
  · simpa only [W,originalCCZForestHiddenLowWeight,F,if_pos hs] using hW
  · simp only [W,originalCCZForestHiddenLowWeight,F,if_neg hs,Finset.sum_const_zero,le_refl,implies_true, true_and,zero_le_one]

/-- The visible prefix fixes the disclosed members in chronological
order. -/
def originalCCZForestDisclosedOrders : (k : ℕ) → Visible v P start k → Fin k → Order
  | 0, () => Fin.elim0
  | k+1, (p,a) => Fin.lastCases a.2.1 (originalCCZForestDisclosedOrders k p)

/-- The hidden prefix records the actual strict decoded use labels at
each original clock, preserving their dependence on the code. -/
def originalCCZForestHiddenLabels (H : Type) :
    (k : ℕ) → (p : Visible v P start k) →
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p → Fin k → UseLabels
  | 0, (), _ => Fin.elim0
  | k+1, (p,a), z =>
    let old := originalCCZForestHiddenLabels H k p z.1
    if hk : k < R.nodes then
      let h := chosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z
      Fin.lastCases (originalCCZNodeRefinementLabels (bad := bad leaf k hk) h).1 old
    else Fin.lastCases (fun _ => default) old

attribute [local irreducible] originalCCZForestHiddenLabels originalCCZForestDisclosedOrders

/-- Integrate the original private order tape after fixing a visible
and a strict clear prefix. The read may retain an arbitrary dependence
on the private tape. -/
theorem originalCCZForestHiddenOrder_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (H : Type) (k : ℕ) (p : Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (read : (Fin k → Order) → Y) :
    let label := originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z
    let member := originalCCZForestDisclosedOrders start k p
    let selected (i : Fin k) := (originalNodeSelectedOrderEquiv (label i)).symm (member i)
    (Fintype.card (Fin k → Order) : ℂ)⁻¹ • (∑ order : Fin k → Order,
      if ∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (label i j).2.2) (order i j) then read order else 0) =
      ((Fintype.card Order : ℂ)⁻¹)^k • read selected := by
  intro label member selected
  have hMean := originalForestSelectedOrder_mean (K := Fin k) (Y := Y) label member read
  change ((Fintype.card Order : ℂ)⁻¹)^(Fintype.card (Fin k)) • read selected = _ at hMean
  rw [Fintype.card_fin] at hMean
  refine Eq.trans ?_ hMean.symm
  apply congrArg ((Fintype.card (Fin k → Order) : ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun order _ => ?_
  by_cases h : ∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (label i j).2.2) (order i j)
  · simp only [if_pos h]
  · simp only [if_neg h]

/-- The clear weight of one complete original visible and hidden
prefix is the product of the normalized low weights on that actual
trajectory. Its independent private order guards are charged by the
chronological selector mean. -/
def originalCCZForestHiddenWeight (H : Type) (base : H → Clear R) (initialWeight : H → ℝ)
    (fallback : RegisterBasis v 3 → ℂ) :
    (k : ℕ) → (p : Visible v P start k) →
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p → ℝ
  | 0, (), z => initialWeight z
  | k+1, (p,a), z =>
    if hk : k < R.nodes then
      originalCCZForestHiddenWeight H base initialWeight fallback k p z.1 *
        originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a z.1
          (chosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
    else 0

/-- The total original clear trajectory weight stays at most one at
each fixed visible prefix and private code. -/
theorem originalCCZForestHiddenWeight_subprobability (H : Type) [Fintype H] (base : H → Clear R)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h))
    (initialWeight : H → ℝ) (hInitial : (∀ h, 0 ≤ initialWeight h) ∧ ∑ h, initialWeight h ≤ 1)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (k : ℕ) (hk : k ≤ R.nodes) (p : Visible v P start k) :
    let weight := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback k p
    (∀ z, 0 ≤ weight z) ∧ ∑ z, weight z ≤ 1 := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact hInitial
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    have hk' : k < R.nodes := hk
    let Hp := OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p
    let F := fields split tracks start gates reports cap leaf initial k p a hk'
    let Z := OriginalCCZNodeRefinement split tracks R.π cap F (raw (v := v) cap F) (bad leaf k hk')
    let instZ : Fintype Z := inferInstanceAs (Fintype (OriginalCCZNodeRefinement split tracks R.π cap F (raw (v := v) cap F) (bad leaf k hk')))
    let I := if h : k < R.nodes then
      let F := fields split tracks start gates reports cap leaf initial k p a h
      OriginalCCZNodeRefinement split tracks R.π cap F (raw (v := v) cap F) (bad leaf k h)
      else Unit
    letI : Fintype I := by
      unfold I
      split <;> infer_instance
    let W (h : Hp) := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback k p h
    let Wlocal (h : Hp) (z : Z) := originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback
      k hk' p a h z
    let e : I ≃ Z := Equiv.cast (dif_pos hk')
    let Hn := OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)
    let eProd : Hn ≃ Hp × I := Equiv.refl (Hp × I)
    let weight (z : Hn) := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback (k+1) (p,a) z
    obtain ⟨hW,hWsum⟩ := ih hk'.le p
    have hLocal (h : Hp) := originalCCZForestHiddenLowWeight_subprobability split tracks start gates reports cap leaf initial
      H base hBase fallback hFallback k hk' p a h
    change (∀ z : Hn, 0 ≤ weight z) ∧ _
    have hProduct (z : Hp × I) :
        originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback (k+1) (p,a) z =
          W z.1 * Wlocal z.1 (e.toFun z.2) := by
      simp only [originalCCZForestHiddenWeight,dif_pos hk',W,Wlocal,e,chosenRefinement]
      rfl
    refine ⟨?_,?_⟩
    · intro z
      change 0 ≤ weight z
      rw [show weight z = _ from hProduct (eProd.toFun z)]
      exact mul_nonneg (hW (eProd.toFun z).1) ((hLocal (eProd.toFun z).1).1 (e.toFun (eProd.toFun z).2))
    let weightProd (z : Hp × I) := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback (k+1) (p,a) z
    have hSum : (∑ z : Hn, weight z) = ∑ z : Hp × I, weightProd z := Fintype.sum_equiv eProd _ _ fun _ => rfl
    change (∑ z : Hn, weight z) ≤ 1
    rw [hSum,Fintype.sum_prod_type]
    have hReindex (h : Hp) := @Fintype.sum_equiv I Z ℝ inferInstance instZ inferInstance e
      (fun z : I => Wlocal h (e.toFun z)) (fun z : Z => Wlocal h z) (fun _ => rfl)
    refine (Finset.sum_le_sum fun h _ => ?_).trans hWsum
    simp only [weightProd,hProduct,← Finset.mul_sum]
    rw [hReindex h]
    exact (mul_le_mul_of_nonneg_left (hLocal h).2 (hW h)).trans_eq (mul_one _)

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
