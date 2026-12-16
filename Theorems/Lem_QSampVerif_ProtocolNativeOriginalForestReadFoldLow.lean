import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadStep

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

universe u

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} (P : Prover)
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)

private abbrev start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev Family (m : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev Visible := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (V lam C) P (start beforeCCZ lam C))
private abbrev Leaf := Roots R → Fin (14^D lam C) → Bool
private abbrev Clear := Roots R → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ
private abbrev rank (j : Roots R) (node : CCZTreeNode (D lam C)) := (R.literalForestNodeEquiv (j,node)).val

variable (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)

variable {P R place orders slots}

private abbrev Actual (member : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
    (prior := prior) (bank := bank) (retained := retained) (offset := offset) R place orders slots member k
private abbrev Runtime := OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C)

variable (spec : Runtime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : Roots R → CCZPublicMembers (D lam C)) (j : Roots R) (node : CCZTreeNode (D lam C))
variable (A : Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
  member (rank R j node))
variable (a : Path P (start beforeCCZ lam C+(rank R j node)*Rounds) Rounds) (m : Pick)

private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Order := Fin 14 → Fin 3 → Bool

private abbrev makeCell (κ : ℕ) (a : Path P (start beforeCCZ lam C+κ*Rounds) Rounds)
    (m : Pick) (q : Mask (V lam C)) (s : Syn (V lam C) × Syn (V lam C)) (d : OriginalDecoderPauliTape (V lam C))
    (i : Inactive (V lam C)) (l : SyndromeRetiredBank (V lam C)) (b : Alt (V lam C)) :
    OriginalCCZVisibleCell (V lam C) P (start beforeCCZ lam C) κ :=
  (a,m,q,s,d,i,l,b)

def originalForestPrivateOrder (k : ℕ) : Order :=
  if hk : k < R.nodes then
    let (j,node) := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    fun i g => R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
  else fun _ _ => false

theorem originalForestPrivateOrder_at (j : Roots R) (node : CCZTreeNode (D lam C)) :
    originalForestPrivateOrder (R := R) (rank R j node) =
      fun i g => R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false := by
  let e := R.literalForestNodeEquiv (j,node)
  have he : R.literalForestNodeEquiv.symm ⟨e.val,e.isLt⟩ = (j,node) :=
    R.literalForestNodeEquiv.symm_apply_apply (j,node)
  unfold originalForestPrivateOrder
  rw [dif_pos e.isLt]
  exact congrArg (fun (x : Roots R × CCZTreeNode (D lam C)) =>
    fun i g => R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt x.1).before x.2) i g) false) he

/-- The genuine low pad read at a literal reply and Pauli history is the
sum of the actual recursive successor reads with their original
strict decoded order guards. -/
theorem originalForestActualRead_low_sum
    (leaf : Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) [Fintype H] (base : H → Clear R) (fallback : RegisterBasis (V lam C) 3 → ℂ)
    (p : Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P (rank R j node))
    (hold : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H (rank R j node) p)
    (q : Mask (V lam C)) (s : Syn (V lam C) × Syn (V lam C)) (d : OriginalDecoderPauliTape (V lam C))
    (i : Inactive (V lam C)) (l : SyndromeRetiredBank (V lam C)) (b : Alt (V lam C))
    (hLow : originalCCZNodeLow (V lam C) split q s d (R.originalCCZNodeBadIndex leaf j node)) :
    let k := rank R j node
    let st := start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let v := V lam C
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let x := makeCell (beforeCCZ := beforeCCZ) k a m q s d i l b
    let chosen := currentMember R state.member j node m
    let Q := (R.rootAt j).layout
    let F := NativeCCZRun.originalCCZForestVisibleFieldsAt split tracks st g r cap k (j,node) state x
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let record (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tail := originalPlacedTailReports v cap F
    let current := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p hold
    let bad := R.originalCCZNodeBadIndex leaf j node
    let K := Q.originalNodeFrontierAmbientOperator node (chosen j) split tracks record tail
      (Q.originalCCZNodeRetainedOperator node (chosen j) split tracks cap F q s d state.operator bad) i l b
    let retired := R.originalCCZForestRetiredUpdate chosen j node Q split tracks state.retired (record,tail,i,l)
    ∀ A : Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member k,
    originalForestActualPrefix spec splitState leaf initial k p = some A →
    NativeCCZRun.originalCCZForestVisibleWidth v F cap →
    (∑ y : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,x),
      (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback (originalForestPrivateOrder (R := R))
        k p x hold y) : ℂ) • originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,x) y) =
    ∑ h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad,
      let weight := originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d (fun i => current j (node.childSource i))
        (fun labels => ∀ i, m i = orderedNativeUseMembers (useDecodedBit (labels.1 i).2.2) (originalForestPrivateOrder (R := R) k i)) h
      let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d (fun i => current j (node.childSource i)) fallback h
      let nextClear := Function.update current j (Function.update (current j) (.inr node) parent)
      (weight : ℂ) • originalForestActualReadOn (k+1) chosen
        (OriginalForestActualFamily.next? spec state.member j node A a m) K nextClear fresh retired blank := by
  intro k st g r cap v state x chosen Q F raw record tail current bad K retired A hA hWidth
  let e := R.originalCCZForestHiddenSnocAt split tracks st g r cap leaf splitState R.π H j node p x
  let Z := OriginalCCZNodeRefinement split tracks R.π cap F raw bad
  let Hp := NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H k p
  letI : Fintype Z := inferInstanceAs (Fintype (OriginalCCZNodeRefinement split tracks R.π cap F raw bad))
  let f (z : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,x)) :=
    (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback (originalForestPrivateOrder (R := R))
        k p x hold z) : ℂ) • originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,x) z
  have hReindex : (∑ z, f z) = ∑ u : Hp × Z, f (e.symm u) :=
    Fintype.sum_equiv e f (fun u => f (e.symm u)) (fun z => congrArg f (e.symm_apply_apply z).symm)
  change (∑ z, f z) = _
  rw [hReindex,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  let keep (b : Labels) := ∀ i, m i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (originalForestPrivateOrder (R := R) k i)
  have hKernel (hh : Hp) := R.originalCCZForestHiddenGuardedKernel_at split tracks st g r cap leaf splitState H base fallback
    (originalForestPrivateOrder (R := R)) j node p x hold (e.symm (hh,z)) keep (fun _ => Iff.rfl)
  have hE (hh : Hp) : e (e.symm (hh,z)) = (hh,z) := e.apply_symm_apply _
  let gated (u : Hp × Z) := if u.1 = hold ∧ NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧
      originalCCZNodeLow v split q s d bad then originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d
        (fun i => current j (node.childSource i)) keep u.2 else 0
  have hWeight (hh : Hp) : R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
      (originalForestPrivateOrder (R := R)) k p x hold (e.symm (hh,z)) =
      if hh = hold then originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d
        (fun i => current j (node.childSource i)) keep z else 0 := by
    have hKernel := hKernel hh
    dsimp only at hKernel
    change _ = gated (e (e.symm (hh,z))) at hKernel
    refine hKernel.trans ((congrArg gated (hE hh)).trans ?_)
    change (if hh = hold ∧ NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split q s d bad
      then _ else 0) = (if hh = hold then _ else 0)
    by_cases he : hh = hold
    · rw [if_pos ⟨he,hWidth,hLow⟩,if_pos he]
    · rw [if_neg (fun hs => he hs.1),if_neg he]
  rw [Finset.sum_eq_single_of_mem hold (Finset.mem_univ _) (fun hh _ hn => by
    simp only [f,hWeight,if_neg hn,Complex.ofReal_zero,zero_smul])]
  have hData := R.originalCCZForestHiddenSnocAt_data split tracks st g r cap leaf splitState H base fallback j node
    p x (e.symm (hold,z)) keep
  have hClear : R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback (k+1) (p,x)
      (e.symm (hold,z)) =
    Function.update current j (Function.update (current j) (.inr node)
      (originalCCZNodeRefinementParent split tracks R.π cap F raw q s d (fun i => current j (node.childSource i)) fallback z)) := by
    dsimp only at hData
    have hh := hData.2.2.1
    let update (u : Hp × Z) :=
      let old := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p u.1
      Function.update old j (Function.update (old j) (.inr node)
        (originalCCZNodeRefinementParent split tracks R.π cap F raw q s d
          (fun i => old j (node.childSource i)) fallback u.2))
    change _ = update (e (e.symm (hold,z))) at hh
    exact hh.trans (congrArg update (hE hold))
  have hRead := originalForestActualRead_succ_at spec leaf splitState initial fresh blank H base fallback j node p x
    (e.symm (hold,z)) A hA
  simp only [f,hWeight]
  rw [hRead,hClear]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
