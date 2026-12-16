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
def originalCCZForestVisibleFieldsAt
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (k : ℕ) (address : Roots R × CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    NativePacketPathFields P.n :=
  let (j,node) := address
  let member := currentMember R state.member j node cell.2.1
  let clock := start+k*Rounds
  let Q := (R.rootAt j).layout
  let command := Q.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports cap
  NativePacketPathFields.adaptive P command clock Rounds cell.1 state.prior

def originalCCZForestVisibleFields
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    NativePacketPathFields P.n :=
  originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (R.literalForestNodeEquiv.symm ⟨k,hk⟩) state cell

theorem originalCCZForestVisibleFields_at
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (j : Roots R) (node : CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P)
    (cell : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let hk := (R.literalForestNodeEquiv (j,node)).isLt
    originalCCZForestVisibleFields split tracks start gates reports cap k hk state cell =
      originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (j,node) state cell := by
  intro k hk
  exact congrArg (fun address => originalCCZForestVisibleFieldsAt split tracks start gates reports cap k address state cell)
    (R.literalForestNodeEquiv.symm_apply_apply (j,node))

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

def originalCCZForestChosenRefinement (π : Code v) (H : Type) (k : ℕ) (p : Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a)) :
    OriginalCCZNodeRefinement split tracks π cap (fields split tracks start gates reports cap leaf initial k p a hk)
      (raw (v := v) cap (fields split tracks start gates reports cap leaf initial k p a hk)) (bad leaf k hk) :=
  cast (dif_pos hk) z.2

/-- The histories extending a fixed visible prefix consist exactly of
an earlier strict history and one current original refinement. -/
def originalCCZForestHiddenSnocEquiv (π : Code v) (H : Type) (k : ℕ) (p : Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes) :
    let F := fields split tracks start gates reports cap leaf initial k p a hk
    OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a) ≃
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p ×
        OriginalCCZNodeRefinement split tracks π cap F (raw (v := v) cap F) (bad leaf k hk) :=
  (Equiv.refl _).prodCongr (Equiv.cast (dif_pos hk))

theorem originalCCZForestHiddenSnocEquiv_apply (π : Code v) (H : Type) (k : ℕ) (p : Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a)) :
    originalCCZForestHiddenSnocEquiv split tracks start gates reports cap leaf initial π H k p a hk z =
      (z.1,originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial π H k p a hk z) := rfl

private abbrev fieldsAt (j : Roots R) (node : CCZTreeNode depth)
    (p : Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val) :=
  let k := (R.literalForestNodeEquiv (j,node)).val
  originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (j,node)
    (state split tracks start gates reports cap leaf initial k p) a

private theorem hFieldAddress (j : Roots R) (node : CCZTreeNode depth)
    (p : Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val) :
    let e := R.literalForestNodeEquiv (j,node)
    fields split tracks start gates reports cap leaf initial e.val p a e.isLt =
      fieldsAt split tracks start gates reports cap leaf initial j node p a :=
  originalCCZForestVisibleFields_at split tracks start gates reports cap j node
    (state split tracks start gates reports cap leaf initial (R.literalForestNodeEquiv (j,node)).val p) a

private theorem hBadAddress (j : Roots R) (node : CCZTreeNode depth) :
    let e := R.literalForestNodeEquiv (j,node)
    bad leaf e.val e.isLt = R.originalCCZNodeBadIndex leaf j node :=
  congrArg (fun x => R.originalCCZNodeBadIndex leaf x.1 x.2) (R.literalForestNodeEquiv.symm_apply_apply (j,node))

/-- Reindex the next hidden prefix by the original refinement type
at its named physical node. -/
def originalCCZForestHiddenSnocAt (π : Code v) (H : Type) (j : Roots R) (node : CCZTreeNode depth)
    (p : Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val) :
    let e := R.literalForestNodeEquiv (j,node)
    let F := fieldsAt split tracks start gates reports cap leaf initial j node p a
    OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (e.val+1) (p,a) ≃
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H e.val p ×
        OriginalCCZNodeRefinement split tracks π cap F (raw (v := v) cap F) (R.originalCCZNodeBadIndex leaf j node) :=
  let e := R.literalForestNodeEquiv (j,node)
  (originalCCZForestHiddenSnocEquiv split tracks start gates reports cap leaf initial π H e.val p a e.isLt).trans
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg₂
      (fun F bad => OriginalCCZNodeRefinement split tracks π cap F (raw (v := v) cap F) bad)
      (hFieldAddress split tracks start gates reports cap leaf initial j node p a) (hBadAddress leaf j node))))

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
      let keep := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial π H k p a hk z
      let parent := originalCCZNodeRefinementParent split tracks π cap F (raw (v := v) cap F)
        a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (fun i => prev j (node.childSource i)) fallback keep
      Function.update prev j (Function.update (prev j) (.inr node) parent)
    else prev

theorem originalCCZForestHiddenClear_succ (π : Code v) (H : Type) (base : H → Clear R)
    (fallback : RegisterBasis v 3 → ℂ) (k : ℕ) (hk : k < R.nodes) (p : Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a)) :
    let i := address (R := R) k hk
    let F := fields split tracks start gates reports cap leaf initial k p a hk
    let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial π H base fallback k p z.1
    let parent := originalCCZNodeRefinementParent split tracks π cap F (raw (v := v) cap F)
      a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (fun j => prev i.1 (i.2.childSource j)) fallback
      (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial π H k p a hk z)
    originalCCZForestHiddenClear split tracks start gates reports cap leaf initial π H base fallback (k+1) (p,a) z =
      Function.update prev i.1 (Function.update (prev i.1) (.inr i.2) parent) := by
  intro i F prev parent
  rw [originalCCZForestHiddenClear,dif_pos hk]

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
    let next := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a h z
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
  let h := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z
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
      let h := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z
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
          (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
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
      simp only [originalCCZForestHiddenWeight,dif_pos hk',W,Wlocal,e,originalCCZForestChosenRefinement]
      rfl
    refine ⟨?_,?_⟩
    · intro z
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

/-- The original hidden refinement kernel joins a successor to its
actual predecessor, preserving all earlier strict decoded choices. -/
def originalCCZForestHiddenKernel (H : Type) (base : H → Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (k : ℕ) (p : Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (old : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)) : ℝ :=
  if hk : k < R.nodes then
    if z.1 = old then
      originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a z.1
        (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
    else 0
  else 0

/-- At an original visible prefix the exact conditional clear product
is the weight of its finite dependent chronological fold. -/
theorem originalCCZForestHiddenWeight_eq_dependentWeight (H : Type) [Fintype H]
    (base : H → Clear R) (initialWeight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ)
    (k : ℕ) (p : Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    originalCCZDependentWeight (fun _ : Unit => initialWeight)
      (fun k p a _ => originalCCZForestHiddenKernel split tracks start gates reports cap leaf initial H base fallback k p a) k p () z =
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback k p z := by
  induction k with
  | zero => rcases p with ⟨⟩; rfl
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    simp only [originalCCZDependentWeight,originalCCZForestHiddenKernel,originalCCZForestHiddenWeight]
    by_cases hk : k < R.nodes
    · simp only [dif_pos hk,ih]
      rw [Finset.sum_eq_single_of_mem z.1 (Finset.mem_univ _) (fun u _ hu => by rw [if_neg (Ne.symm hu),mul_zero]),if_pos rfl]
    · simp only [dif_neg hk,mul_zero,Finset.sum_const_zero]

/-- The original private order guard on an actual strict successor is
the equality with its uniquely recovered current order. -/
def originalCCZForestHiddenGuardedKernel (H : Type) (base : H → Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (orders : ℕ → Order) (k : ℕ) (p : Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (old : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)) : ℝ :=
  if hk : k < R.nodes then
    if orders k = originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z then
      originalCCZForestHiddenKernel split tracks start gates reports cap leaf initial H base fallback k p a old z
    else 0
  else 0

/-- The guarded fold uses the same clear trajectory product with the
strict compatible original order coordinates. -/
def originalCCZForestHiddenCompatible (H : Type) (orders : ℕ → Order)
    (k : ℕ) (p : Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) : Prop :=
  ∀ i : Fin k, orders i = (originalNodeSelectedOrderEquiv
    (originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z i)).symm
      (originalCCZForestDisclosedOrders start k p i)

theorem originalCCZForestHiddenCompatible_succ (H : Type) (orders : ℕ → Order)
    (k : ℕ) (hk : k < R.nodes) (p : Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)) :
    originalCCZForestHiddenCompatible split tracks start gates reports cap leaf initial H orders (k+1) (p,a) z ↔
      orders k = originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z ∧
      originalCCZForestHiddenCompatible split tracks start gates reports cap leaf initial H orders k p z.1 := by
  unfold originalCCZForestHiddenCompatible
  have hLast : originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H (k+1) (p,a) z (Fin.last k) =
      (originalCCZNodeRefinementLabels (bad := bad leaf k hk)
        (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)).1 := by
    simp only [originalCCZForestHiddenLabels,dif_pos hk,Fin.lastCases_last]
  have hOld (i : Fin k) :
      originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H (k+1) (p,a) z i.castSucc =
      originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z.1 i := by
    simp only [originalCCZForestHiddenLabels,dif_pos hk,Fin.lastCases_castSucc]
  constructor
  · intro h
    have ht := h (Fin.last k)
    simp only [hLast,originalCCZForestDisclosedOrders,Fin.lastCases_last,Fin.val_last] at ht
    refine ⟨ht,fun i => ?_⟩
    have hi := h i.castSucc
    simpa only [hOld,originalCCZForestDisclosedOrders,Fin.lastCases_castSucc,Fin.val_castSucc] using hi
  · intro ⟨h,ho⟩ i
    revert i
    apply Fin.lastCases
    · simpa only [hLast,originalCCZForestDisclosedOrders,Fin.lastCases_last,Fin.val_last,originalCCZForestHiddenOrder] using h
    · intro i
      simpa only [hOld,originalCCZForestDisclosedOrders,Fin.lastCases_castSucc,Fin.val_castSucc] using ho i

theorem originalCCZForestHiddenGuardedWeight_eq (H : Type) [Fintype H] (base : H → Clear R)
    (initialWeight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ) (orders : ℕ → Order)
    (k : ℕ) (p : Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    originalCCZDependentWeight (fun _ : Unit => initialWeight)
      (fun k p a _ => originalCCZForestHiddenGuardedKernel split tracks start gates reports cap leaf initial H base fallback orders k p a)
      k p () z =
      if originalCCZForestHiddenCompatible split tracks start gates reports cap leaf initial H orders k p z then
        originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback k p z else 0 := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    simp only [originalCCZDependentWeight,originalCCZForestHiddenCompatible,originalCCZForestHiddenWeight,Fin.forall_fin_zero,if_true]
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · simp only [originalCCZDependentWeight,originalCCZForestHiddenGuardedKernel,originalCCZForestHiddenKernel,
        originalCCZForestHiddenWeight,dif_pos hk,
        originalCCZForestHiddenCompatible_succ split tracks start gates reports cap leaf initial H orders k hk p a z]
      by_cases hc : orders k = originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z
      · simp only [hc,if_true,true_and]
        rw [Finset.sum_eq_single_of_mem z.1 (Finset.mem_univ _) (fun u _ hu => by rw [if_neg (Ne.symm hu),mul_zero]),if_pos rfl,ih]
        split <;> simp only [zero_mul]
      · simp only [hc,if_false,false_and,mul_zero,Finset.sum_const_zero]
    · simp only [originalCCZDependentWeight,originalCCZForestHiddenGuardedKernel,originalCCZForestHiddenWeight,
        dif_neg hk,mul_zero,Finset.sum_const_zero,ite_self]

/-- The named-node hidden reindexing preserves the physical selector,
the normalized next plaintext, and the exact low weight. -/
theorem originalCCZForestHiddenSnocAt_data (H : Type) (base : H → Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (j : Roots R) (node : CCZTreeNode depth)
    (p : Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H
      ((R.literalForestNodeEquiv (j,node)).val+1) (p,a))
    (keep : (UseLabels × (Fin 11 → BellLabel)) → Prop) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let hk := (R.literalForestNodeEquiv (j,node)).isLt
    let F := fieldsAt split tracks start gates reports cap leaf initial j node p a
    let e := originalCCZForestHiddenSnocAt split tracks start gates reports cap leaf initial R.π H j node p a
    let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p (e z).1
    let child (i : Fin 14) := prev j (node.childSource i)
    let bad := R.originalCCZNodeBadIndex leaf j node
    let parent := originalCCZNodeRefinementParent split tracks R.π cap F (raw (v := v) cap F) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
      child fallback (e z).2
    (e z).1 = z.1 ∧
    originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z =
      (originalNodeSelectedOrderEquiv (originalCCZNodeRefinementLabels (bad := bad) (e z).2).1).symm a.2.1 ∧
    originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback (k+1) (p,a) z =
      Function.update prev j (Function.update (prev j) (.inr node) parent) ∧
    ((originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 bad) →
      (if keep (originalCCZNodeRefinementLabels (bad := bad) (e z).2) then
        originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a
          (e z).1 (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
        else 0) =
      originalCCZNodeRefinementWeight split tracks R.π cap F (raw (v := v) cap F) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 child keep (e z).2) := by
  intro k hk F e prev child badAt parent
  let refinement := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z
  have hF := hFieldAddress split tracks start gates reports cap leaf initial j node p a
  have hBad := hBadAddress leaf j node
  have hIndex : address (R := R) k hk = (j,node) := R.literalForestNodeEquiv.symm_apply_apply (j,node)
  have hj : (address (R := R) k hk).1 = j := congrArg Prod.fst hIndex
  have hn : (address (R := R) k hk).2 = node := congrArg Prod.snd hIndex
  have hRaw := originalCCZNodeRefinement_cast split tracks R.π cap hF hBad a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 child fallback
    (fun _ => True) refinement
  change originalCCZNodeRefinementLabels (bad := bad leaf k hk) refinement = originalCCZNodeRefinementLabels (bad := badAt) (e z).2 ∧
    _ = parent ∧ _ = _ at hRaw
  refine ⟨rfl,?_,?_,?_⟩
  · unfold originalCCZForestHiddenOrder
    exact congrArg (fun b => (originalNodeSelectedOrderEquiv b.1).symm a.2.1) hRaw.1
  · rw [originalCCZForestHiddenClear_succ split tracks start gates reports cap leaf initial R.π H base fallback k hk p a z]
    simp only [hj,hn]
    exact congrArg (fun v => Function.update prev j (Function.update (prev j) (.inr node) v)) hRaw.2.1
  · intro hw
    have hw' : originalCCZForestVisibleWidth v (fields split tracks start gates reports cap leaf initial k p a hk) cap ∧
        originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (bad leaf k hk) := by
      rw [hF,hBad]
      exact hw
    unfold originalCCZForestHiddenLowWeight
    dsimp only
    rw [if_pos hw']
    simp only [hj,hn]
    rw [originalCCZNodeRefinementWeight_keep split tracks R.π cap F (raw (v := v) cap F) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 child keep]
    exact if_congr Iff.rfl hRaw.2.2 rfl

theorem originalCCZForestHiddenGuardedKernel_at (H : Type) (base : H → Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (orders : ℕ → Order) (j : Roots R) (node : CCZTreeNode depth)
    (p : Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val)
    (old : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H
      (R.literalForestNodeEquiv (j,node)).val p)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H
      ((R.literalForestNodeEquiv (j,node)).val+1) (p,a))
    (keep : (UseLabels × (Fin 11 → BellLabel)) → Prop)
    (hKeep : ∀ b, keep b ↔ ∀ i, a.2.1 i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2)
      (orders (R.literalForestNodeEquiv (j,node)).val i)) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let F := fieldsAt split tracks start gates reports cap leaf initial j node p a
    let badAt := R.originalCCZNodeBadIndex leaf j node
    let e := originalCCZForestHiddenSnocAt split tracks start gates reports cap leaf initial R.π H j node p a
    let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p old
    originalCCZForestHiddenGuardedKernel split tracks start gates reports cap leaf initial H base fallback orders k p a old z =
      if (e z).1 = old ∧ originalCCZForestVisibleWidth v F cap ∧
          originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 badAt then
        originalCCZNodeRefinementWeight split tracks R.π cap F (raw (v := v) cap F) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
          (fun i => prev j (node.childSource i)) keep (e z).2
      else 0 := by
  intro k F badAt e prev
  have hk : k < R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  obtain ⟨hPrev,hOrder,_,hW⟩ := originalCCZForestHiddenSnocAt_data split tracks start gates reports cap leaf initial H base
    fallback j node p a z keep
  have hSel : orders k = originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z ↔
      keep (originalCCZNodeRefinementLabels (bad := badAt) (e z).2) := by
    rw [hOrder,hKeep]
    exact (originalNodeSelectedOrderEquiv_iff _ _ _).symm
  simp only [originalCCZForestHiddenGuardedKernel,originalCCZForestHiddenKernel,dif_pos hk]
  by_cases hp : (e z).1 = old
  · subst old
    rw [if_pos hPrev.symm]
    by_cases hl : originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 badAt
    · rw [if_pos (And.intro rfl hl)]
      have hEq := hW hl
      change (if keep (originalCCZNodeRefinementLabels (bad := badAt) (e z).2) then
        originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a
          (e z).1 (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
        else 0) = _ at hEq
      by_cases h : keep (originalCCZNodeRefinementLabels (bad := badAt) (e z).2)
      · rw [if_pos (hSel.mpr h)]
        rw [if_pos h,hPrev] at hEq
        exact hEq
      · rw [if_neg (h ∘ hSel.mp)]
        rw [if_neg h] at hEq
        exact hEq
    · have hl' : ¬(originalCCZForestVisibleWidth v (fields split tracks start gates reports cap leaf initial k p a hk) cap ∧
          originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (bad leaf k hk)) := by
        rw [hFieldAddress split tracks start gates reports cap leaf initial j node p a,hBadAddress leaf j node]
        exact hl
      have hBoth : ¬ ((e z).1 = (e z).1 ∧ originalCCZForestVisibleWidth v F cap ∧
        originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 badAt) := fun h => hl h.2
      rw [if_neg hBoth]
      simp only [originalCCZForestHiddenLowWeight,if_neg hl',ite_self]
  · have hp' : z.1 ≠ old := hPrev ▸ hp
    have hBoth : ¬ ((e z).1 = old ∧ originalCCZForestVisibleWidth v F cap ∧
        originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 badAt) := fun h => hp h.1
    rw [if_neg hp',if_neg hBoth]
    simp only [ite_self]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
