import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHiddenState
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSlotTransport
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeSend

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open NativeProgramEncoding OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

namespace CCZGlobalPreparationLayout

/-- The original public node messages depend only on the selected
physical packet assignment and the literal transcript clock. -/
theorem originalCCZSelectedNodeNext_eq_of_place {v depth ambient : ℕ}
    {before after before' after' : List PreparationTreeKind}
    (L : CCZGlobalPreparationLayout v depth ambient before after)
    (M : CCZGlobalPreparationLayout v depth ambient before' after') (hPlace : L.place = M.place)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ) :
    L.originalCCZSelectedNodeNext node member split tracks start gates reports cap =
      M.originalCCZSelectedNodeNext node member split tracks start gates reports cap := by
  funext t
  unfold originalCCZSelectedNodeNext
  by_cases hk : t.length-start < cczDistillationNodeRounds
  · rw [dif_pos hk,dif_pos hk]
    have h := L.roundEval_eq_of_place M hPlace split tracks node member ⟨t.length-start,hk⟩
    have code_eq {a b : EvalCircuit} (e : a = b) (ha : a.N ≤ ambient) (hb : b.N ≤ ambient) :
        evalProgram ambient gates reports a ha = evalProgram ambient gates reports b hb := by
      cases e
      rfl
    exact congrArg (List.take cap) (code_eq h _ _)
  · rw [dif_neg hk,dif_neg hk]

end CCZGlobalPreparationLayout

namespace NativeCCZRun

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Roots R → Fin (14^depth) → Bool
private abbrev Rounds := cczDistillationNodeRounds

variable {v depth ambient : ℕ} {R T : NativeCCZRun v depth ambient} {P : Prover}

/-- The same visible operator and original physical records on the
reindexed roots of another original run with the same job plan. -/
def OriginalCCZForestVisibleState.rebase (state : R.OriginalCCZForestVisibleState P) (jobs : R.jobs = T.jobs) :
    T.OriginalCCZForestVisibleState P :=
  let e := R.originalCCZRootIndexEquiv T jobs
  ⟨state.prior,state.member ∘ e.symm,state.retired ∘ e.symm,state.operator⟩

theorem originalCCZForestCurrentMember_rebase (jobs : R.jobs = T.jobs)
    (member : Roots R → CCZPublicMembers depth) (j : Roots R) (node : CCZTreeNode depth)
    (m : Fin 14 → Fin 3 → Bool) :
    let e := R.originalCCZRootIndexEquiv T jobs
    currentMember T (member ∘ e.symm) (e j) node m = (currentMember R member j node m) ∘ e.symm := by
  cases R
  cases T
  cases jobs
  rfl

theorem originalCCZForestVisibleFieldsAt_rebase (jobs : R.jobs = T.jobs)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap k : ℕ)
    (j : Roots R) (node : CCZTreeNode depth) (state : R.OriginalCCZForestVisibleState P)
    (a : OriginalCCZVisibleCell v P start k) :
    let e := R.originalCCZRootIndexEquiv T jobs
    (R.rootAt j).layout.place = (T.rootAt (e j)).layout.place →
    originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (j,node) state a =
      originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (e j,node) (state.rebase jobs) a := by
  intro e hPlace
  let member := currentMember R state.member j node a.2.1
  let target := currentMember T (state.rebase jobs).member (e j) node a.2.1
  have hm : target (e j) = member j := by
    unfold target
    rw [show (state.rebase jobs).member = state.member ∘ e.symm from rfl,originalCCZForestCurrentMember_rebase]
    exact congrArg member (e.symm_apply_apply j)
  let clock := start+k*Rounds
  change NativePacketPathFields.adaptive P
      ((R.rootAt j).layout.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports cap)
      clock Rounds a.1 state.prior =
    NativePacketPathFields.adaptive P
      ((T.rootAt (e j)).layout.originalCCZSelectedNodeNext node (target (e j)) split tracks clock gates reports cap)
      clock Rounds a.1 state.prior
  rw [hm,(R.rootAt j).layout.originalCCZSelectedNodeNext_eq_of_place (T.rootAt (e j)).layout hPlace]

theorem originalCCZNodeBadIndex_rebase (jobs : R.jobs = T.jobs) (leaf : Leaf R) (j : Roots R) (node : CCZTreeNode depth) :
    let e := R.originalCCZRootIndexEquiv T jobs
    T.originalCCZNodeBadIndex (leaf ∘ e.symm) (e j) node = R.originalCCZNodeBadIndex leaf j node := by
  intro e
  unfold originalCCZNodeBadIndex
  rw [Function.comp_apply,e.symm_apply_apply]

variable (R)
variable (code : Equiv.Perm (Positions v)) (orders : List Bool) (hLength : orders.length = R.roster.length)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ)
variable (leaf : Leaf R)

private abbrev secretRun := R.withSecrets code orders hLength

/-- A single visible update uses the same original native chronology,
retired reports, and ciphertext map throughout the private key family. -/
theorem originalCCZForestVisibleAt_withSecrets (k : ℕ) (addr : Roots R × CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P) (a : OriginalCCZVisibleCell v P start k) :
    let T := secretRun R code orders hLength
    (originalCCZForestVisibleAt split tracks start gates reports cap leaf k addr state a).rebase (T := T) rfl =
      originalCCZForestVisibleAt (R := T) split tracks start gates reports cap leaf k addr (state.rebase (T := T) rfl) a := by
  obtain ⟨j,node⟩ := addr
  obtain ⟨a,m,q,s,d,i,l,b⟩ := a
  rfl

/-- After any literal history, the actual code and order family carries
one common visible original forest state. -/
theorem originalCCZForestVisibleState_withSecrets (initial : R.OriginalCCZForestVisibleState P)
    (k : ℕ) (p : OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start) k) :
    let T := secretRun R code orders hLength
    (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p).rebase (T := T) rfl =
      originalCCZForestVisibleState (R := T) split tracks start gates reports cap leaf (initial.rebase (T := T) rfl) k p := by
  intro T
  induction k with
  | zero =>
    rcases p with ⟨⟩
    rfl
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · have ht : k < T.nodes := hk
      simp only [originalCCZForestVisibleState,dif_pos hk,dif_pos ht,← ih p]
      exact R.originalCCZForestVisibleAt_withSecrets code orders hLength split tracks start gates reports cap leaf k _ _ a
    · have ht : ¬k < T.nodes := hk
      simp only [originalCCZForestVisibleState,dif_neg hk,dif_neg ht,ih p]

end NativeCCZRun

end

end QSampVerif.TriorthogonalCCZ
