import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadFoldLow
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualHigh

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

private theorem sum_add_of_cells {A Y : Type*} [Fintype A] [AddCommMonoid Y]
    {f g h : A → Y} (cell : ∀ a, f a = g a + h a) :
    (∑ a, f a) = (∑ a, g a) + ∑ a, h a :=
  (Finset.sum_congr rfl fun a _ => cell a).trans Finset.sum_add_distrib

private theorem sum_smul_three_comm {A B C D Y : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid Y] [Module ℂ Y] (weight : A → ℂ) (f : A → B → C → D → Y) :
    (∑ a, weight a • ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, weight a • f a b c d := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

private abbrev makeCell (κ : ℕ) (a : Path P (start beforeCCZ lam C+κ*Rounds) Rounds)
    (m : Pick) (q : Mask (V lam C)) (s : Syn (V lam C) × Syn (V lam C)) (d : OriginalDecoderPauliTape (V lam C))
    (i : Inactive (V lam C)) (l : SyndromeRetiredBank (V lam C)) (b : Alt (V lam C)) :
    OriginalCCZVisibleCell (V lam C) P (start beforeCCZ lam C) κ :=
  (a,m,q,s,d,i,l,b)

private theorem visibleCell_sum {v st k : ℕ} {Y : Type*} [AddCommMonoid Y]
    (f : OriginalCCZVisibleCell v P st k → Y) :
    (∑ x, f x) = ∑ (a : Path P (st+k*Rounds) Rounds), ∑ (m : Pick), ∑ (q : Mask v),
      ∑ (s : Syn v × Syn v), ∑ (d : OriginalDecoderPauliTape v), ∑ (i : Inactive v),
      ∑ (l : SyndromeRetiredBank v), ∑ (b : Alt v), f (a,m,q,s,d,i,l,b) := by
  refine (Fintype.sum_prod_type f).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,u))).trans (Finset.sum_congr rfl fun m _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,m,u))).trans (Finset.sum_congr rfl fun q _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,m,q,u))).trans (Finset.sum_congr rfl fun s _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,m,q,s,u))).trans (Finset.sum_congr rfl fun d _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,m,q,s,d,u))).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact Fintype.sum_prod_type (fun u => f (a,m,q,s,d,i,u))

private theorem sum_visible_split {v st k : ℕ} {Y : Type*} [AddCommMonoid Y]
    (native high : Path P (st+k*Rounds) Rounds → Pick → Y)
    (continuation : OriginalCCZVisibleCell v P st k → Y)
    (step : ∀ a m, native a m = high a m +
      ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v, ∑ i : Inactive v,
        ∑ l : SyndromeRetiredBank v, ∑ b : Alt v, continuation (a,m,q,s,d,i,l,b)) :
    (∑ a, ∑ m, native a m) = (∑ a, ∑ m, high a m) + ∑ x, continuation x := by
  refine Eq.trans (sum_add_of_cells fun a => sum_add_of_cells (step a)) ?_
  exact congrArg ((∑ a, ∑ m, high a m) + ·) (visibleCell_sum continuation).symm

/-- On an actual admitted original prefix, the complete suffix is the
sum of the stopped first-high read and the exact guarded continuation
over visible and strict hidden successor histories. -/
theorem originalForestActualRead_named_step
    (leaf : Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (hStart : splitState.prior.length = start beforeCCZ lam C)
    (hClock : start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) [Fintype H] (base : H → Clear R) (fallback : RegisterBasis (V lam C) 3 → ℂ)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h)) (hFallback : nativePlainMass fallback = 1)
    (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hBlank : ∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (p : Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P (rank R j node))
    (h : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H (rank R j node) p) :
    let k := rank R j node
    let st := start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let v := V lam C
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
    (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i) (R.originalCCZTreePrefix k i) (state.retired i)) →
    ∀ A : Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) state.member k,
    originalForestActualPrefix spec splitState leaf initial k p = some A →
    originalForestActualRead spec leaf splitState initial fresh blank H base fallback k p h =
      OriginalForestActualFamily.highRead spec state.member j node A (R.rootAt j).layout state.prior
        state.operator clear fresh state.retired blank leaf +
      ∑ a : OriginalCCZVisibleCell v P st k,
        ∑ z : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,a),
          (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
            (originalForestPrivateOrder (R := R)) k p a h z) : ℂ) •
          originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,a) z := by
  intro k st g r cap v state clear hRet A hA
  have hk : k < R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  have hLen : state.prior.length = st+k*Rounds := R.originalCCZForestVisibleState_prior_length split tracks st g r cap
    leaf splitState hStart k hk.le p
  have hClear := R.originalCCZForestHiddenClear_invariant split tracks st g r cap leaf splitState H base hBase fallback hFallback k hk.le p h
  have hNode := OriginalForestActualFamily.nodeRead_step spec state.member j node A hClock (R.rootAt j).layout rfl
    state.prior hLen state.operator clear fresh state.retired blank hFresh hRet hBlank leaf hClear fallback hFallback
  conv_lhs =>
    unfold originalForestActualRead
    rw [hA]
  dsimp only at hNode
  refine hNode.trans ?_
  let continuation (a : OriginalCCZVisibleCell v P st k) :=
    ∑ z : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,a),
      (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
        (originalForestPrivateOrder (R := R)) k p a h z) : ℂ) •
        originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,a) z
  let Q := (R.rootAt j).layout
  let bad := R.originalCCZNodeBadIndex leaf j node
  let high (a : Path P (st+k*Rounds) Rounds) (m : Pick) :=
    ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
      OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
        state.retired blank leaf a m q s d
  refine sum_visible_split _ high continuation fun a m => ?_
  dsimp only [high]
  let cell (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
      (i : Inactive v) (l : SyndromeRetiredBank v) (b : Alt v) :=
    makeCell (beforeCCZ := beforeCCZ) k a m q s d i l b
  let chosen := currentMember R state.member j node m
  let F := NativePacketPathFields.adaptive P (Q.originalCCZSelectedNodeNext node (chosen j) split tracks (st+k*Rounds) g r cap)
    (st+k*Rounds) Rounds a state.prior
  have hZero (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
      (i : Inactive v) (l : SyndromeRetiredBank v) (b : Alt v)
      (hn : ¬(NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split q s d bad)) :
      continuation (cell q s d i l b) = 0 := by
    let x := cell q s d i l b
    let keep (b : Labels) := ∀ i, m i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (originalForestPrivateOrder (R := R) k i)
    have hz (z : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,x)) :
        R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
          (originalForestPrivateOrder (R := R)) k p x h z = 0 := by
      have hh := R.originalCCZForestHiddenGuardedKernel_at split tracks st g r cap leaf splitState H base fallback
        (originalForestPrivateOrder (R := R)) j node p x h z keep (fun _ => Iff.rfl)
      dsimp only at hh
      refine hh.trans (if_neg ?_)
      intro hz
      exact hn ⟨hz.2.1,hz.2.2⟩
    unfold continuation
    refine Finset.sum_eq_zero fun z _ => ?_
    change (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
      (originalForestPrivateOrder (R := R)) k p x h z) : ℂ) • _ = 0
    rw [hz z,Complex.ofReal_zero,zero_smul]
  by_cases hw : NativeCCZRun.originalCCZForestVisibleWidth v F cap
  · refine (if_pos hw).trans (sum_add_of_cells fun q => sum_add_of_cells fun s => sum_add_of_cells fun d => ?_)
    by_cases hl : originalCCZNodeLow v split q s d bad
    · refine (if_pos hl).trans ?_
      have hHigh : OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
          state.retired blank leaf a m q s d = 0 := by
        unfold OriginalForestActualFamily.highCell
        exact if_neg (fun h => h.2 hl)
      refine Eq.trans ?_ ((congrArg (· + _) hHigh).trans (zero_add _)).symm
      let B := selectedFamily R state.member j node A.family m
      let E := selectedPadEquiv R state.member j node lam C m
      let seed : R.originalCCZForestSlots lam C k chosen → Pad (Positions v) := fun _ => ⟨0,0⟩
      have hB (p : R.originalCCZForestSlots lam C k chosen → Pad (Positions v)) : B.witness p = A.family.witness (E.symm p) :=
        (congrArg B.witness (E.apply_symm_apply p).symm).trans (selectedFamily_witness R state.member j node A.family m (E.symm p))
      have hGeo : B.HasGeometry := fun p => by rw [hB]; exact A.geometry _
      have hOrder : (B.witness seed).run.orders = R.orders := by rw [hB]; exact A.order _
      have hSelected (labels : Labels) :=
        onNode_selected_eq_common R chosen j node B hGeo a seed hOrder labels
      have hKeep : (onNode R chosen j node B seed a).selected =
          (fun labels => ∀ i, m i = orderedNativeUseMembers (useDecodedBit (labels.1 i).2.2) (originalForestPrivateOrder (R := R) k i)) := by
        funext labels
        apply propext
        rw [originalForestPrivateOrder_at]
        simpa only [chosen,currentMember_at] using hSelected labels
      let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
      let Z := OriginalCCZNodeRefinement split tracks R.π cap F raw bad
      let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
      let tail := originalPlacedTailReports v cap F
      let child (i : Fin 14) := clear j (node.childSource i)
      let weight (selected : Labels → Prop) (z : Z) : ℂ :=
        originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d child selected z
      let read (z : Z) (i : Inactive v) (l : SyndromeRetiredBank v) (b : Alt v) :=
        let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d child fallback z
        let K := Q.originalNodeFrontierAmbientOperator node (chosen j) split tracks records tail
          (Q.originalCCZNodeRetainedOperator node (chosen j) split tracks cap F q s d state.operator bad) i l b
        let rr := R.originalCCZForestRetiredUpdate chosen j node Q split tracks state.retired (records,tail,i,l)
        originalForestActualReadOn (k+1) chosen (OriginalForestActualFamily.next? spec state.member j node A a m)
          K (Function.update clear j (Function.update (clear j) (.inr node) parent)) fresh rr blank
      let readSum (selected : Labels → Prop) := ∑ z : Z, weight selected z • ∑ i, ∑ l, ∑ b, read z i l b
      change readSum (onNode R chosen j node B seed a).selected = _
      refine (congrArg readSum hKeep).trans ((sum_smul_three_comm (weight _) read).trans ?_)
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
      exact (originalForestActualRead_low_sum spec j node a m leaf splitState initial fresh blank H base fallback p h q s d i l b
        hl A hA hw).symm
    · refine (if_neg hl).trans ?_
      have hHigh : NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d bad := ⟨hw,hl⟩
      have hC : (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ b : Alt v, continuation (cell q s d i l b)) = 0 := by
        simp only [hZero q s d _ _ _ (fun h => hl h.2),Finset.sum_const_zero]
      let high := OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
        state.retired blank leaf a m q s d
      refine Eq.trans ?_ ((congrArg (high + ·) hC).trans (add_zero high)).symm
      exact (if_pos hHigh).symm
  · refine (if_neg hw).trans ?_
    have hStop (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) (i : Inactive v)
        (l : SyndromeRetiredBank v) (b : Alt v) := hZero q s d i l b (fun h => hw h.1)
    have hHigh (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :
        OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
          state.retired blank leaf a m q s d = 0 := by
      unfold OriginalForestActualFamily.highCell
      exact if_neg (fun h => hw h.1)
    change 0 = (∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
      OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
        state.retired blank leaf a m q s d) +
      ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v, ∑ i : Inactive v,
        ∑ l : SyndromeRetiredBank v, ∑ b : Alt v, continuation (cell q s d i l b)
    simp only [hStop,hHigh,Finset.sum_const_zero,add_zero]


end

end QSampVerif.HNTest.NativeMeasurement
