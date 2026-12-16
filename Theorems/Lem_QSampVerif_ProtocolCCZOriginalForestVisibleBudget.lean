import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestLowCharge
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleState
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureChoice

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Roots R → Fin (14^depth) → Bool
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient)
variable (P : Prover) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)

attribute [local irreducible] refMass originalCCZForestReference originalNodeFrontierAmbientOperator originalCCZNodeRetainedOperator

/-- The common original reference mass on the chosen physical cut. -/
def originalCCZForestVisibleBudget
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (k : ℕ) (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient) : ℝ :=
  refMass (R.originalCCZForestReference
    (R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k state.member)) state.retired blank) state.operator

/-- At a fixed original disclosed member the sum of the exact next
reference charges over literal replies and Pauli records conserves the
incoming visible physical reference. -/
theorem originalCCZForestVisibleBudget_step
    (fresh : Fresh v lam ambient C)
    (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (j : Roots R) (node : CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient) (pick : Pick) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := start+k*Rounds
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let members := currentMember R state.member j node pick
    let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members)
    let hk := (R.literalForestNodeEquiv (j,node)).isLt
    (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i)
      (R.originalCCZTreePrefix k i) (state.retired i)) →
    SupportedAwayFrom (Set.range all) blank →
    clock+154 ≤ P.steps.length →
    (∑ raw : Path P clock Rounds, ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : Alt v,
        let next := originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state (raw,pick,q,s,d,i,l,a)
        R.originalCCZForestVisibleBudget P geom (k+1) next blank) =
      R.originalCCZForestVisibleBudget P geom k state blank := by
  intro k clock geom members all hk hRet hBlank hLen
  let Q := (R.rootAt j).layout
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) members j node
  let future := R.originalCCZForestPlaceOn geom J
  let advance := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) members)
  let ξ := R.originalCCZForestExterior all state.retired blank
  let cmd := Q.originalCCZSelectedNodeNext node (members j) split tracks clock gates reports cap
  let fields (raw : Path P clock Rounds) := NativePacketPathFields.adaptive P cmd clock Rounds raw state.prior
  have chart (i : Roots R) : (R.originalCCZReplayBlock B hJobs i).place = (R.rootAt i).layout.place :=
    (R.originalCCZReplayBlock B hJobs i).place_eq_of_roster (R.rootAt i).layout
      ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt i).jobsEq)).trans (hRoster.trans (R.rootAt i).rosterEq.symm))
  have hb : (R.originalCCZReplayBlock B hJobs j).fullBankPlace node (members j) = Q.fullBankPlace node (members j) := by
    unfold fullBankPlace Q
    rw [chart j]
  have ha : (R.originalCCZReplayBlock B hJobs j).originalNodeDecoderActivePlace node (members j) =
      Q.originalNodeDecoderActivePlace node (members j) := by
    unfold originalNodeDecoderActivePlace Q
    rw [chart j]
  have ⟨hApart,hAll⟩ := R.originalCCZForestPlaceOn_cut B hJobs hRoster fresh hFresh members j node
  have ⟨hNext,hRetired⟩ := R.originalCCZForestPlaceOn_next B hJobs hRoster fresh hFresh members j node
  rw [hb] at hApart hAll
  rw [ha] at hNext
  rw [chart j] at hRetired
  have hPast := currentMember_past R state.member j node pick
  have hRet' (i : Roots R) : (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (members i)
      (R.originalCCZTreePrefix k i) (state.retired i) := by
    simpa only [TreeResidueSupported,RetiredAgree,chart i] using
      R.originalCCZForestResidue_of_pastMembers k state.member members hPast i (state.retired i) (hRet i)
  have hξ : ∀ x : Qubits ambient, ξ (ambientPacketBasis all x).2 =
      (∏ i : Roots R, state.retired i x) * blank x :=
    R.originalCCZForestExterior_at B hJobs hRoster fresh hFresh k hk.le members state.retired blank hRet' hBlank
  have hSum := Q.originalNodeLiteralPlacedCharge_total node (members j) split tracks P cmd clock cap state.prior hLen
    all future advance hApart hAll hNext hRetired ξ state.operator
  have hAddress : R.literalForestNodeEquiv.symm ⟨k,hk⟩ = (j,node) :=
    R.literalForestNodeEquiv.symm_apply_apply (j,node)
  calc
    _ = ∑ raw : Path P clock Rounds, ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap (fields raw) q s d all advance ξ state.operator i l := by
      refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun d _ => ?_
      have hCell (i : Inactive v) (l : SyndromeRetiredBank v) (a : Alt v) :=
        congrArg (fun address => R.originalCCZForestVisibleBudget P geom (k+1)
          (originalCCZForestVisibleAt split tracks start gates reports cap leaf k address state (raw,pick,q,s,d,i,l,a)) blank) hAddress
      refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun a _ => hCell i l a) ?_
      simp only [originalCCZForestVisibleAt,originalCCZForestVisibleBudget]
      exact R.originalCCZForestLowCharge_eq members j node Q split tracks cap (fields raw) q s d
        all future advance hApart hAll hNext hRetired state.retired blank state.operator (R.originalCCZNodeBadIndex leaf j node) hξ
    _ = refMass (R.originalCCZForestReference all state.retired blank) state.operator := by
      unfold originalCCZForestReference
      exact hSum
    _ = _ := by
      have hSlots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) k state.member members hPast
      exact congrArg (fun S => refMass (R.originalCCZForestReference (R.originalCCZForestPlaceOn geom S) state.retired blank)
        state.operator) hSlots.symm

/-- The uniform original order cost per fixed disclosed member makes
the exact visible reference charges a single incoming trace budget. -/
theorem originalCCZForestVisibleBudget_orderMean
    (fresh : Fresh v lam ambient C)
    (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient) :
    let clock := start+k*Rounds
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k state.member)
    (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i)
      (R.originalCCZTreePrefix k i) (state.retired i)) →
    SupportedAwayFrom (Set.range all) blank →
    clock+154 ≤ P.steps.length →
    (Fintype.card Pick : ℝ)⁻¹ * (∑ cell : OriginalCCZVisibleCell v P start k,
      R.originalCCZForestVisibleBudget P geom (k+1)
        (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell) blank) =
      R.originalCCZForestVisibleBudget P geom k state blank := by
  intro clock geom all hRet hBlank hLen
  obtain ⟨⟨j,node⟩,hr⟩ := R.literalForestNodeEquiv.surjective ⟨k,hk⟩
  have hk' : (R.literalForestNodeEquiv (j,node)).val = k := congrArg Fin.val hr
  subst k
  let k := (R.literalForestNodeEquiv (j,node)).val
  let f (a : OriginalCCZVisibleCell v P start k) :=
    R.originalCCZForestVisibleBudget P geom (k+1)
      (originalCCZForestVisibleStep split tracks start gates reports cap leaf k (R.literalForestNodeEquiv (j,node)).isLt state a) blank
  have hFixed (pick : Pick) := R.originalCCZForestVisibleBudget_step P B hJobs hRoster fresh hFresh
    split tracks start gates reports cap leaf j node state blank pick hRet
  have hAll (pick : Pick) : (∑ raw : Path P clock Rounds, ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : Alt v, f (raw,pick,q,s,d,i,l,a)) =
      R.originalCCZForestVisibleBudget P geom k state blank := by
    apply hFixed pick _ hLen
    have hslots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) k state.member
      (currentMember R state.member j node pick) (currentMember_past R state.member j node pick)
    rw [← hslots]
    exact hBlank
  have hf : (∑ a : OriginalCCZVisibleCell v P start k, f a) = ∑ pick : Pick,
      ∑ raw : Path P clock Rounds, ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : Alt v, f (raw,pick,q,s,d,i,l,a) := by
    unfold OriginalCCZVisibleCell
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  change (Fintype.card Pick : ℝ)⁻¹ * (∑ a, f a) = _
  rw [hf]
  simp only [hAll,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hCard : (Fintype.card Pick : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc,inv_mul_cancel₀ hCard,one_mul]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
