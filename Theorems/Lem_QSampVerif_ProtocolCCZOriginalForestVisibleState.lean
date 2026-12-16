import Theorems.Lem_QSampVerif_CCZNativeOriginalDependentFold
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRefineInvariant
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSurvivingPads
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPublicChoice
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureChoice
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestMonotone

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Roots R → Fin (14^depth) → Bool

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (P : Prover)

/-- At each physical cut the original transcript, disclosed members,
retired physical records, and common ciphertext depend only on the
visible raw and Pauli history. -/
structure OriginalCCZForestVisibleState where
  prior : Transcript
  member : Roots R → CCZPublicMembers depth
  retired : Roots R → QState ambient
  operator : Matrix (Qubits P.n) (Qubits ambient) ℂ

variable {R P}

/-- The visible update at the given node on its selected original
physical chart. -/
def originalCCZForestVisibleAt
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (k : ℕ) (address : Roots R × CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    R.OriginalCCZForestVisibleState P :=
  let (j,node) := address
  let ⟨raw,pick,q,s,d,i,l,a⟩ := cell
  let member := currentMember R state.member j node pick
  let clock := start+k*Rounds
  let Q := (R.rootAt j).layout
  let command := Q.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports cap
  let F := NativePacketPathFields.adaptive P command clock Rounds raw state.prior
  let records (i : Fin 14) := (useBankRawRecordEquiv v).symm
    (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i)
  let tail := originalPlacedTailReports v cap F
  let M := Q.originalCCZNodeRetainedOperator node (member j) split tracks cap F q s d state.operator
    (R.originalCCZNodeBadIndex leaf j node)
  ⟨adaptiveResourceHistory P command clock Rounds raw state.prior, member,
    R.originalCCZForestRetiredUpdate member j node Q split tracks state.retired (records,tail,i,l),
    Q.originalNodeFrontierAmbientOperator node (member j) split tracks records tail M i l a⟩

/-- The deterministic visible step at the exact literal node clock. -/
def originalCCZForestVisibleStep
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    R.OriginalCCZForestVisibleState P :=
  originalCCZForestVisibleAt split tracks start gates reports cap leaf k (R.literalForestNodeEquiv.symm ⟨k,hk⟩) state cell

theorem originalCCZForestVisibleStep_member
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    let address := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell).member =
      currentMember R state.member address.1 address.2 cell.2.1 := by
  intro address
  change (originalCCZForestVisibleAt split tracks start gates reports cap leaf k address state cell).member = _
  obtain ⟨j,node⟩ := address
  obtain ⟨raw,pick,q,s,d,i,l,a⟩ := cell
  rfl

/-- Compose the original visible steps in child-first forest order. -/
def originalCCZForestVisibleState
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R)
    (initial : R.OriginalCCZForestVisibleState P) :
    (k : ℕ) → OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start) k → R.OriginalCCZForestVisibleState P
  | 0, () => initial
  | k+1, (p,a) =>
    let prev := originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
    if hk : k < R.nodes then originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk prev a else prev

theorem originalCCZForestVisibleStep_prior_length
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell).prior.length =
      state.prior.length+Rounds := by
  obtain ⟨raw,pick,q,s,d,i,l,a⟩ := cell
  unfold originalCCZForestVisibleStep originalCCZForestVisibleAt
  generalize R.literalForestNodeEquiv.symm ⟨k,hk⟩ = address
  obtain ⟨j,node⟩ := address
  exact adaptiveResourceHistory_length P _ _ _ raw state.prior

theorem originalCCZForestVisibleState_prior_length
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
    (hInitial : initial.prior.length = start)
    (k : ℕ) (hk : k ≤ R.nodes) (p : OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start) k) :
    (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p).prior.length =
      start+k*Rounds := by
  induction k with
  | zero => rcases p with ⟨⟩; simpa only [originalCCZForestVisibleState,Nat.zero_mul,Nat.add_zero] using hInitial
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    have h : k < R.nodes := hk
    rw [originalCCZForestVisibleState,dif_pos h,originalCCZForestVisibleStep_prior_length,ih h.le p,Nat.succ_mul,Nat.add_assoc]

theorem originalCCZForestVisibleStep_past
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k)
    (i : Roots R) (node : CCZTreeNode depth) (h : (R.literalForestNodeEquiv (i,node)).val < k) :
    (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell).member i node =
      state.member i node := by
  obtain ⟨raw,pick,q,s,d,a,l,b⟩ := cell
  generalize ha : R.literalForestNodeEquiv.symm ⟨k,hk⟩ = address
  obtain ⟨j,t⟩ := address
  have hr : (R.literalForestNodeEquiv (j,t)).val = k :=
    congrArg Fin.val ((congrArg R.literalForestNodeEquiv ha).symm.trans (R.literalForestNodeEquiv.apply_symm_apply _))
  unfold originalCCZForestVisibleStep
  rw [ha]
  exact (currentMember_past R state.member j t pick i node (hr.symm ▸ h)).symm

/-- Each visible retirement preserves support on the exact already
consumed packets of the original forest. -/
theorem originalCCZForestVisibleStep_retired
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k)
    (hRet : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i)
      (R.originalCCZTreePrefix k i) (state.retired i)) :
    let next := originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell
    ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (next.member i)
      (R.originalCCZTreePrefix (k+1) i) (next.retired i) := by
  intro next i
  obtain ⟨raw,pick,q,s,d,a,l,b⟩ := cell
  generalize ha : R.literalForestNodeEquiv.symm ⟨k,hk⟩ = address
  obtain ⟨j,node⟩ := address
  have hr : (R.literalForestNodeEquiv (j,node)).val = k :=
    congrArg Fin.val ((congrArg R.literalForestNodeEquiv ha).symm.trans (R.literalForestNodeEquiv.apply_symm_apply _))
  let member := currentMember R state.member j node pick
  have hRet' (u : Roots R) : (R.rootAt u).layout.TreeResidueSupported (member u)
      (R.originalCCZTreePrefix (R.literalForestNodeEquiv (j,node)).val u) (state.retired u) :=
    R.originalCCZForestResidue_of_pastMembers _ state.member member (currentMember_past R state.member j node pick) u _
      (hr.symm ▸ hRet u)
  have hAt : next = originalCCZForestVisibleAt split tracks start gates reports cap leaf k (j,node)
      state (raw,pick,q,s,d,a,l,b) :=
    congrArg (fun address => originalCCZForestVisibleAt split tracks start gates reports cap leaf k address state
      (raw,pick,q,s,d,a,l,b)) ha
  rw [hAt]
  dsimp only [originalCCZForestVisibleAt]
  have hPrefix := congrArg (fun rank => R.originalCCZTreePrefix (rank+1) i) hr
  rw [← hPrefix]
  exact R.originalCCZForestRetiredUpdate_supported member j node (R.rootAt j).layout rfl split tracks state.retired _ hRet' i

/-- A later visible cut only drops original live packet slots. -/
theorem originalCCZForestVisibleStep_live_subset {lam : ℕ} {C : TargetCircuit}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    R.originalCCZForestSlots lam C (k+1) (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell).member ⊆
      R.originalCCZForestSlots lam C k state.member := by
  obtain ⟨raw,pick,q,s,d,a,l,b⟩ := cell
  generalize ha : R.literalForestNodeEquiv.symm ⟨k,hk⟩ = address
  obtain ⟨j,node⟩ := address
  have hr : (R.literalForestNodeEquiv (j,node)).val = k :=
    congrArg Fin.val ((congrArg R.literalForestNodeEquiv ha).symm.trans (R.literalForestNodeEquiv.apply_symm_apply _))
  let member := currentMember R state.member j node pick
  have hSlots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) _ state.member member
    (currentMember_past R state.member j node pick)
  have hs := (R.originalCCZForestSlots_succ_subset (lam := lam) (C := C) member j node).trans hSlots.symm.subset
  rw [hr] at hs
  simpa only [originalCCZForestVisibleStep,ha,originalCCZForestVisibleAt,member] using hs

theorem originalCCZForestVisibleState_retired
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
    (hRet : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i)) :
    ∀ (k : ℕ), k ≤ R.nodes → ∀ p : OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start) k,
    let state := originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
    ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i) (R.originalCCZTreePrefix k i) (state.retired i) := by
  intro k
  induction k with
  | zero => intro _ p; rcases p with ⟨⟩; exact hRet
  | succ k ih =>
    intro hk p
    obtain ⟨p,a⟩ := p
    have hk' : k < R.nodes := hk
    simpa only [originalCCZForestVisibleState,dif_pos hk'] using
      originalCCZForestVisibleStep_retired split tracks start gates reports cap leaf k hk'
        (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p) a (ih hk'.le p)

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
