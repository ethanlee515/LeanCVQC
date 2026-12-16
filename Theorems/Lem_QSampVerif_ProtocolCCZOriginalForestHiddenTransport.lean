import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleTransport
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestWeightEnvelope

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Roots R → Fin (14^depth) → Bool
private abbrev Clear {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :=
  Roots R → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient : ℕ} {P : Prover} (R : NativeCCZRun v depth ambient)
variable (newCode : Code v) (orders : List Bool) (hLength : orders.length = R.roster.length)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)

private abbrev T := R.withSecrets newCode orders hLength
private abbrev rebased := initial.rebase (T := T R newCode orders hLength) rfl
private abbrev state {R : NativeCCZRun v depth ambient} (leaf : Leaf R)
    (initial : R.OriginalCCZForestVisibleState P) (k : ℕ) (p : Visible v P start k) :=
  originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p

/-- The actual visible fields selecting the strict refinement alphabet
are common for every private code and order table on this chart. -/
theorem originalCCZForestVisibleFields_withSecrets (k : ℕ) (hk : k < R.nodes)
    (p : Visible v P start k) (a : OriginalCCZVisibleCell v P start k) :
    let T := R.withSecrets newCode orders hLength
    let ht : k < T.nodes := hk
    originalCCZForestVisibleFields split tracks start gates reports cap k hk
      (state split tracks start gates reports cap leaf initial k p) a =
    originalCCZForestVisibleFields (R := T) split tracks start gates reports cap k ht
      (state split tracks start gates reports cap leaf (rebased R newCode orders hLength initial) k p) a := by
  intro T ht
  have hState := R.originalCCZForestVisibleState_withSecrets newCode orders hLength split tracks start gates reports cap leaf initial k p
  dsimp only at hState
  refine Eq.trans ?_ (congrArg (fun s : T.OriginalCCZForestVisibleState P =>
    originalCCZForestVisibleFields (R := T) split tracks start gates reports cap k ht s a) hState)
  let addr := R.literalForestNodeEquiv.symm ⟨k,hk⟩
  change originalCCZForestVisibleFieldsAt split tracks start gates reports cap k addr
      (state split tracks start gates reports cap leaf initial k p) a =
    originalCCZForestVisibleFieldsAt (R := T) split tracks start gates reports cap k addr
      ((state split tracks start gates reports cap leaf initial k p).rebase (T := T) rfl) a
  rfl

/-- For a fixed code, the actual strict hidden trajectory type is
independent of the unopened and already recovered private orders. -/
theorem originalCCZForestHiddenPrefix_withSecrets (π : Code v) (H : Type)
    (k : ℕ) (p : Visible v P start k) :
    let T := R.withSecrets newCode orders hLength
    OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p =
      OriginalCCZForestHiddenPrefix (R := T) split tracks start gates reports cap leaf
        (rebased R newCode orders hLength initial) π H k p := by
  intro T
  induction k with
  | zero =>
    rcases p with ⟨⟩
    rfl
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · have ht : k < T.nodes := hk
      simp only [OriginalCCZForestHiddenPrefix,dif_pos hk,dif_pos ht,ih p]
      have hf := R.originalCCZForestVisibleFields_withSecrets newCode orders hLength split tracks start gates reports cap leaf initial k hk p a
      let i := R.literalForestNodeEquiv.symm ⟨k,hk⟩
      exact congrArg (fun F =>
        OriginalCCZForestHiddenPrefix (R := T) split tracks start gates reports cap leaf (rebased R newCode orders hLength initial) π H k p ×
          OriginalCCZNodeRefinement split tracks π cap F (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1))
            (R.originalCCZNodeBadIndex leaf i.1 i.2)) hf
    · have ht : ¬k < T.nodes := hk
      simp only [OriginalCCZForestHiddenPrefix,dif_neg hk,dif_neg ht,ih p]

private abbrev fieldAt {R : NativeCCZRun v depth ambient} (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
    (k : ℕ) (hk : k < R.nodes) (p : Visible v P start k) (a : OriginalCCZVisibleCell v P start k) :=
  originalCCZForestVisibleFields split tracks start gates reports cap k hk
    (state split tracks start gates reports cap leaf initial k p) a

private abbrev badAt (k : ℕ) (hk : k < R.nodes) :=
  let i := R.literalForestNodeEquiv.symm ⟨k,hk⟩
  R.originalCCZNodeBadIndex leaf i.1 i.2

private abbrev rawAt (F : NativePacketPathFields P.n) := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)

private abbrev Hidden {R : NativeCCZRun v depth ambient} (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
    (π : Code v) (H : Type) (k : ℕ) (p : Visible v P start k) :=
  OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p

private theorem transfer_fields {A B C D X Y : Type}
    (before : X ≃ A × B) (after : Y ≃ C × D) (previous : A ≃ C) (localMap : B ≃ D) (x : X) :
    after ((before.trans ((previous.prodCongr localMap).trans after.symm)) x) =
      (previous (before x).1,localMap (before x).2) :=
  after.apply_symm_apply _

private abbrev OrdersRun := R.withSecrets R.π orders hLength
private abbrev Old (H : Type) (k : ℕ) (p : Visible v P start k) :=
  Hidden split tracks start gates reports cap leaf initial R.π H k p
private abbrev New (H : Type) (k : ℕ) (p : Visible v P start k) :=
  Hidden (R := OrdersRun R orders hLength) split tracks start gates reports cap leaf
    (rebased R R.π orders hLength initial) R.π H k p

/-- A fixed-code transport carries exactly the original startup label,
strict decoded labels, normalized plaintext, and conditional weights. -/
theorem originalCCZForestHiddenReindexOnOrders_exists (H : Type) (k : ℕ) (hk : k ≤ R.nodes) (p : Visible v P start k) :
    let T := OrdersRun R orders hLength
    let initial' := rebased R R.π orders hLength initial
    ∃ e : Old R split tracks start gates reports cap leaf initial H k p ≃ New R orders hLength split tracks start gates reports cap leaf initial H k p,
    ∀ z, let z' := e z
      originalCCZForestHiddenInitial split tracks start gates reports cap leaf initial H k p z =
        originalCCZForestHiddenInitial (R := T) split tracks start gates reports cap leaf initial' H k p z' ∧
      originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z =
        originalCCZForestHiddenLabels (R := T) split tracks start gates reports cap leaf initial' H k p z' ∧
      ∀ (base : H → Clear R) (weight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ),
        originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z =
          originalCCZForestHiddenClear (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k p z' ∧
        originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback k p z =
          originalCCZForestHiddenWeight (R := T) split tracks start gates reports cap leaf initial' H base weight fallback k p z' := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact ⟨Equiv.refl H,fun _ => ⟨rfl,rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩⟩
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    intro T initial'
    have h : k < R.nodes := hk
    have ht : k < T.nodes := h
    obtain ⟨earlier,hEarlier⟩ := ih h.le p
    let i := R.literalForestNodeEquiv.symm ⟨k,h⟩
    let bad := badAt R leaf k h
    let F := fieldAt split tracks start gates reports cap leaf initial k h p a
    let F' := fieldAt (R := T) split tracks start gates reports cap leaf initial' k ht p a
    have hF : F = F' := R.originalCCZForestVisibleFields_withSecrets R.π orders hLength split tracks start gates reports cap leaf initial k h p a
    let X := OriginalCCZNodeRefinement split tracks R.π cap F (rawAt cap F) bad
    let Y := OriginalCCZNodeRefinement split tracks R.π cap F' (rawAt cap F') bad
    let before := originalCCZForestHiddenSnocEquiv split tracks start gates reports cap leaf initial R.π H k p a h
    let after := originalCCZForestHiddenSnocEquiv (R := T) split tracks start gates reports cap leaf initial' R.π H k p a ht
    let hLocal : X = Y := congrArg (fun G => OriginalCCZNodeRefinement split tracks R.π cap G (rawAt cap G) bad) hF
    let localMap := Equiv.cast hLocal
    let e := before.trans ((earlier.prodCongr localMap).trans after.symm)
    refine ⟨e,?_⟩
    intro z z'
    let chosen := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a h z
    let chosen' := originalCCZForestChosenRefinement (R := T) split tracks start gates reports cap leaf initial' R.π H k p a ht z'
    have hb : before z = (z.1,chosen) := rfl
    have ha : after z' = (z'.1,chosen') := rfl
    let transport (u : Old R split tracks start gates reports cap leaf initial H k p × X) :
        New R orders hLength split tracks start gates reports cap leaf initial H k p × Y :=
      (earlier u.1,localMap u.2)
    have hMove : after z' = transport (before z) := transfer_fields before after earlier localMap z
    have hSelect : transport (before z) = transport (z.1,chosen) := congrArg transport hb
    have hp : (z'.1,chosen') = transport (z.1,chosen) := (ha.symm.trans hMove).trans hSelect
    let TargetPair := New R orders hLength split tracks start gates reports cap leaf initial H k p × Y
    have hFirst : z'.1 = earlier z.1 := congrArg (fun u : TargetPair => u.1) hp
    have hSecond : chosen' = localMap chosen := congrArg (fun u : TargetPair => u.2) hp
    have hParts := And.intro hFirst (hSecond.trans (Equiv.cast_apply hLocal chosen))
    have hSource := (hEarlier z.1).1
    dsimp only at hSource
    have hSource' := congrArg (originalCCZForestHiddenInitial (R := T) split tracks start gates reports cap leaf initial' H k p) hParts.1.symm
    have hLabels := (hEarlier z.1).2.1
    dsimp only at hLabels
    let oldLabels := originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z.1
    let oldLabels' := originalCCZForestHiddenLabels (R := T) split tracks start gates reports cap leaf initial' H k p z'.1
    have hOldLabels : oldLabels = oldLabels' := hLabels.trans (congrArg
      (originalCCZForestHiddenLabels (R := T) split tracks start gates reports cap leaf initial' H k p) hParts.1.symm)
    let transportLabel (G G' : NativePacketPathFields P.n) (he : G = G')
        (a : OriginalCCZNodeRefinement split tracks R.π cap G (rawAt cap G) bad) :
        originalCCZNodeRefinementLabels (bad := bad) a = originalCCZNodeRefinementLabels (bad := bad)
          (cast (congrArg (fun F => OriginalCCZNodeRefinement split tracks R.π cap F (rawAt cap F) bad) he) a) := by
      cases he
      rfl
    have hLabel : originalCCZNodeRefinementLabels (bad := bad) chosen = originalCCZNodeRefinementLabels (bad := bad) chosen' :=
      (transportLabel F F' hF chosen).trans (congrArg (originalCCZNodeRefinementLabels (bad := bad)) hParts.2.symm)
    refine ⟨hSource.trans hSource',?_,?_⟩
    · simp only [originalCCZForestHiddenLabels,dif_pos h,dif_pos ht]
      let join (head : Fin 14 → UseDecodedRecord) (tail : Fin k → Fin 14 → UseDecodedRecord) :
          Fin (k+1) → Fin 14 → UseDecodedRecord := Fin.lastCases (motive := fun _ => Fin 14 → UseDecodedRecord) head tail
      exact congrArg₂ join (congrArg Prod.fst hLabel) hOldLabels
    · intro base weight fallback
      let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z.1
      let prev' := originalCCZForestHiddenClear (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k p z'.1
      let oldWeight := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback k p z.1
      let oldWeight' := originalCCZForestHiddenWeight (R := T) split tracks start gates reports cap leaf initial' H base weight fallback k p z'.1
      have hOld := (hEarlier z.1).2.2 base weight fallback
      dsimp only at hOld
      have hPrev : prev = prev' := hOld.1.trans (congrArg
        (originalCCZForestHiddenClear (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k p) hParts.1.symm)
      have hOldWeight : oldWeight = oldWeight' := hOld.2.trans (congrArg
        (originalCCZForestHiddenWeight (R := T) split tracks start gates reports cap leaf initial' H base weight fallback k p) hParts.1.symm)
      let child (current : Clear R) (j : Fin 14) := current i.1 (i.2.childSource j)
      let q := a.2.2.1
      let s := a.2.2.2.1
      let d := a.2.2.2.2.1
      let keep (_ : (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)) := True
      let transported : OriginalCCZNodeRefinement split tracks R.π cap F' (rawAt cap F') bad :=
        cast (congrArg (fun G => OriginalCCZNodeRefinement split tracks R.π cap G (rawAt cap G) bad) hF) chosen
      have hChosen : chosen' = transported := hParts.2
      have hLocal := originalCCZNodeRefinement_cast split tracks R.π cap hF (rfl : bad = bad) q s d (child prev) fallback keep chosen
      dsimp only at hLocal
      have hp : originalCCZNodeRefinementParent split tracks R.π cap F (rawAt cap F) q s d (child prev) fallback chosen =
          originalCCZNodeRefinementParent split tracks R.π cap F' (rawAt cap F') q s d (child prev') fallback chosen' :=
        hLocal.2.1.trans (congrArg₂ (fun f z =>
          originalCCZNodeRefinementParent split tracks R.π cap F' (rawAt cap F') q s d f fallback z)
          (congrArg child hPrev) hChosen.symm)
      have hw : originalCCZNodeRefinementWeight split tracks R.π cap F (rawAt cap F) q s d (child prev) keep chosen =
          originalCCZNodeRefinementWeight split tracks R.π cap F' (rawAt cap F') q s d (child prev') keep chosen' :=
        hLocal.2.2.trans (congrArg₂ (fun f z =>
          originalCCZNodeRefinementWeight split tracks R.π cap F' (rawAt cap F') q s d f keep z)
          (congrArg child hPrev) hChosen.symm)
      refine ⟨?_,?_⟩
      · have hc := originalCCZForestHiddenClear_succ split tracks start gates reports cap leaf initial R.π H base fallback k h p a z
        have hc' := originalCCZForestHiddenClear_succ (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k ht p a z'
        let install (f : Clear R) (parent : RegisterBasis v 3 → ℂ) :=
          Function.update f i.1 (Function.update (f i.1) (.inr i.2) parent)
        exact hc.trans ((congrArg₂ install hPrev hp).trans hc'.symm)
      · simp only [originalCCZForestHiddenWeight,dif_pos h,dif_pos ht]
        refine congrArg₂ (· * ·) hOldWeight ?_
        unfold originalCCZForestHiddenLowWeight
        let low (G : NativePacketPathFields P.n) := originalCCZForestVisibleWidth v G cap ∧ originalCCZNodeLow v split q s d bad
        have he := congrArg low hF
        change (if low F then _ else 0) = (if low F' then _ else 0)
        by_cases hLow : low F
        · exact (if_pos hLow).trans (hw.trans (if_pos (Eq.mp he hLow)).symm)
        · have hn : ¬low F' := fun hx => hLow (Eq.mpr he hx)
          exact (if_neg hLow).trans (if_neg hn).symm

/-- The fixed-code equivalence between the hidden histories of the
same original ledger equipped with different order words. -/
def originalCCZForestHiddenReindexOnOrders (H : Type) (k : ℕ) (hk : k ≤ R.nodes) (p : Visible v P start k) :
    Old R split tracks start gates reports cap leaf initial H k p ≃ New R orders hLength split tracks start gates reports cap leaf initial H k p :=
  (R.originalCCZForestHiddenReindexOnOrders_exists orders hLength split tracks start gates reports cap leaf initial H k hk p).choose

/-- Opening a different order tape preserves the unguarded clear values. -/
theorem originalCCZForestHiddenValues_withOrders (H : Type) (base : H → Clear R) (weight : H → ℝ)
    (fallback : RegisterBasis v 3 → ℂ) (k : ℕ) (hk : k ≤ R.nodes) (p : Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    let T := OrdersRun R orders hLength
    let initial' := rebased R R.π orders hLength initial
    let z' := R.originalCCZForestHiddenReindexOnOrders orders hLength split tracks start gates reports cap leaf initial H k hk p z
    originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z =
      originalCCZForestHiddenClear (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k p z' ∧
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback k p z =
      originalCCZForestHiddenWeight (R := T) split tracks start gates reports cap leaf initial' H base weight fallback k p z' ∧
    originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z =
      originalCCZForestHiddenLabels (R := T) split tracks start gates reports cap leaf initial' H k p z' := by
  have h := (R.originalCCZForestHiddenReindexOnOrders_exists orders hLength split tracks start gates reports cap leaf initial H k hk p).choose_spec z
  exact ⟨(h.2.2 base weight fallback).1,(h.2.2 base weight fallback).2,h.2.1⟩

/-- An order change preserves the startup label selecting the genuine graph family. -/
theorem originalCCZForestHiddenInitial_reindex (H : Type) (k : ℕ) (hk : k ≤ R.nodes) (p : Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    let T := OrdersRun R orders hLength
    let initial' := rebased R R.π orders hLength initial
    let z' := R.originalCCZForestHiddenReindexOnOrders orders hLength split tracks start gates reports cap leaf initial H k hk p z
    originalCCZForestHiddenInitial split tracks start gates reports cap leaf initial H k p z =
      originalCCZForestHiddenInitial (R := T) split tracks start gates reports cap leaf initial' H k p z' :=
  ((R.originalCCZForestHiddenReindexOnOrders_exists orders hLength split tracks start gates reports cap leaf initial H k hk p).choose_spec z).1

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
