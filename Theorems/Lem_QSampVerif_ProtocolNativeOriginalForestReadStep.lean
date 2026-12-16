import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualPrefix

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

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

/-- Evaluating the actual native suffix at a present boundary gives
the sum of its exact physical Pauli reads at this literal node. -/
theorem OriginalForestActualFamily.pauliRead
    (hClock : start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (V lam C) (D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (common : Transcript) (hCommon : common.length = start beforeCCZ lam C+rank R j node*Rounds)
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (rank R j node) i) (retired i))
    (hBlank : ∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) :
    let k := rank R j node
    let st := start beforeCCZ lam C
    let clock := st+k*Rounds
    let x := commonInput lam C
    let cap := Vfy.msgBound x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let v := V lam C
    let chosen (m : Pick) := currentMember R member j node m
    let B (m : Pick) := selectedFamily R member j node A.family m
    let z (m : Pick) : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W (m : Pick) (a : Path P clock Rounds) := onNode R (chosen m) j node (B m) (z m) a
    let T (m : Pick) := R.originalCCZForestSlots lam C (k+1) (chosen m) → Pad (Positions v)
    letI (m : Pick) : Fintype (T m) := Fintype.ofFinite _
    let D (m : Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    let F (m : Pick) (a : Path P clock Rounds) :=
      NativePacketPathFields.adaptive P (Q.originalCCZSelectedNodeNext node (chosen m j) split tracks clock g r cap) clock Rounds a common
    let cell (a : Path P clock Rounds) (m : Pick) := OriginalForestActualFamily.nodeCell spec member j node A a m
    let child (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
    let out (m : Pick) (p : T m) :=
      pureNodeOutside R (chosen m) j node (B m) (z m) slots clear orders fresh retired blank (D m p).2
    originalForestActualReadOn k member (some A) G clear fresh retired blank =
      ∑ a : Path P clock Rounds, ∑ m : Pick, if NativeCCZRun.originalCCZForestVisibleWidth v (F m a) cap then
        ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
          (Fintype.card (T m) : ℂ)⁻¹ • ∑ p : T m,
            Q.originalNodePauliReadout node (chosen m j) split tracks R.π cap (F m a) q s d G (D m p).1 child
              (out m p) ((cell a m).read p) (W m a).selected
        else 0 := by
  intro k st clock x cap g r v chosen B z W T
  letI (m : Pick) : Fintype (T m) := Fintype.ofFinite _
  intro D F cell child out
  have hMean := protocolNativeOriginalForest_pauliAverage P spec.acceptsPrior R member j node place orders slots Q hChart
    A.family A.geometry A.data spec.useWidth spec.syndromeWidth spec.bellWidth A.tape A.fixedTape
    cell clear fresh retired blank hFresh hRet hBlank G
  have hRounds := originalForest_nodeRemaining (prior := prior) (beforeCCZ := beforeCCZ) R j node hClock
  dsimp only at hRounds
  unfold originalForestActualReadOn
  dsimp only
  rw [← hRounds]
  refine hMean.trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
  let E := selectedPadEquiv R member j node lam C m
  have hSelected (p : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v)) :
      (B m).witness p = A.family.witness (E.symm p) :=
    (congrArg (B m).witness (E.apply_symm_apply p).symm).trans
      (selectedFamily_witness R member j node A.family m (E.symm p))
  have hGeo : (B m).HasGeometry := fun p => by rw [hSelected]; exact A.geometry _
  have hFields : (W m a).publicFields = F m a :=
    onNode_publicFields_eq_common R (chosen m) j node (B m) hGeo Q hChart a (z m) common hCommon
  dsimp only [W,B,chosen,z] at hFields
  rw [hFields]
  dsimp only
  by_cases h : NativeCCZRun.originalCCZForestVisibleWidth v (F m a) cap
  · have ht := h
    unfold NativeCCZRun.originalCCZForestVisibleWidth at ht
    rw [if_pos ht,if_pos h]
  · have ht := h
    unfold NativeCCZRun.originalCCZForestVisibleWidth at ht
    rw [if_neg ht,if_neg h]


/-- The actual native forest read has the exact original low
successors and an explicit stopped term for each first-high cell. -/
theorem OriginalForestActualFamily.nodeRead_step
    (hClock : start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (V lam C) (D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (common : Transcript) (hCommon : common.length = start beforeCCZ lam C+rank R j node*Rounds)
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (rank R j node) i) (retired i))
    (hBlank : ∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (leaf : Leaf R) (hClear : R.OriginalCCZForestClearInvariant leaf (rank R j node) clear)
    (fallback : RegisterBasis (V lam C) 3 → ℂ) (hFallback : nativePlainMass fallback = 1) :
    let k := rank R j node
    let st := start beforeCCZ lam C
    let clock := st+k*Rounds
    let x := commonInput lam C
    let cap := Vfy.msgBound x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let v := V lam C
    let chosen (m : Pick) := currentMember R member j node m
    let B (m : Pick) := selectedFamily R member j node A.family m
    let z (m : Pick) : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W (m : Pick) (a : Path P clock Rounds) := onNode R (chosen m) j node (B m) (z m) a
    let T (m : Pick) := R.originalCCZForestSlots lam C (k+1) (chosen m) → Pad (Positions v)
    letI (m : Pick) : Fintype (T m) := Fintype.ofFinite _
    let D (m : Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    let F (m : Pick) (a : Path P clock Rounds) :=
      NativePacketPathFields.adaptive P (Q.originalCCZSelectedNodeNext node (chosen m j) split tracks clock g r cap) clock Rounds a common
    let cell (a : Path P clock Rounds) (m : Pick) := OriginalForestActualFamily.nodeCell spec member j node A a m
    let child (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
    let out (m : Pick) (p : T m) :=
      pureNodeOutside R (chosen m) j node (B m) (z m) slots clear orders fresh retired blank (D m p).2
    let cc (i : Fin 14) := clear j (node.childSource i)
    let bad := R.originalCCZNodeBadIndex leaf j node
    originalForestActualReadOn k member (some A) G clear fresh retired blank =
      ∑ a : Path P clock Rounds, ∑ m : Pick, if NativeCCZRun.originalCCZForestVisibleWidth v (F m a) cap then
        ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
          if originalCCZNodeLow v split q s d bad then
            let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix (F m a) 1)
            let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
            let tail := originalPlacedTailReports v cap (F m a)
            let M := Q.originalCCZNodeRetainedOperator node (chosen m j) split tracks cap (F m a) q s d G bad
            let K (i : Inactive v) (l : SyndromeRetiredBank v) (b : Alt v) :=
              Q.originalNodeFrontierAmbientOperator node (chosen m j) split tracks records tail M i l b
            let weight := originalCCZNodeRefinementWeight split tracks R.π cap (F m a) raw q s d cc (W m a).selected (bad := bad)
            let parent := originalCCZNodeRefinementParent split tracks R.π cap (F m a) raw q s d cc fallback (bad := bad)
            let clear' (h : OriginalCCZNodeRefinement split tracks R.π cap (F m a) raw bad) := Function.update clear j
              (Function.update (clear j) (.inr node) (parent h))
            let retired' (i : Inactive v) (l : SyndromeRetiredBank v) :=
              R.originalCCZForestRetiredUpdate (chosen m) j node Q split tracks retired (records,tail,i,l)
            let next := OriginalForestActualFamily.next? spec member j node A a m
            ∑ h : OriginalCCZNodeRefinement split tracks R.π cap (F m a) raw bad, (↑(weight h) : ℂ) • ∑ i, ∑ l, ∑ b,
              originalForestActualReadOn (k+1) (chosen m) next (K i l b) (clear' h) fresh (retired' i l) blank
          else
            (Fintype.card (T m) : ℂ)⁻¹ • ∑ p : T m,
              Q.originalNodePauliReadout node (chosen m j) split tracks R.π cap (F m a) q s d G (D m p).1 child
                (out m p) ((cell a m).read p) (W m a).selected
        else 0 := by
  intro k st clock x cap g r v chosen B z W T
  letI (m : Pick) : Fintype (T m) := Fintype.ofFinite _
  intro D F cell child out cc bad
  refine (OriginalForestActualFamily.pauliRead spec member j node A hClock Q hChart common hCommon
    G clear fresh retired blank hFresh hRet hBlank).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  by_cases hw : NativeCCZRun.originalCCZForestVisibleWidth v (F m a) cap
  · have hw' : NativeCCZRun.originalCCZForestVisibleWidth (V lam C)
        (NativePacketPathFields.adaptive P
          (Q.originalCCZSelectedNodeNext node (currentMember R member j node m j) split tracks
            (start beforeCCZ lam C + rank R j node * Rounds) (protocolFourGateSlots lam C)
            (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)))
          (start beforeCCZ lam C + rank R j node * Rounds) Rounds a common) (Vfy.msgBound (commonInput lam C)) := hw
    rw [if_pos hw',if_pos hw]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hl : originalCCZNodeLow v split q s d bad
    · rw [if_pos hl]
      have hClean (i : Fin 14) (hi : bad = some i) (u : Fin 14) (hu : u ≠ i) :=
        R.originalCCZNodeBadIndex_other leaf clear j node hClear i hi u hu
      exact OriginalForestActualFamily.lowRead spec member j node A a m Q hChart common hCommon clear fresh retired blank
        hFresh hRet hBlank q s d G bad hClean hl (originalNativeUseAux ((W m a).oldKeys.1 (bad.getD 0)))
        (W m a).oldKeys (W m a).order fallback hFallback
    · rw [if_neg hl]
  · have hw' : ¬ NativeCCZRun.originalCCZForestVisibleWidth (V lam C)
        (NativePacketPathFields.adaptive P
          (Q.originalCCZSelectedNodeNext node (currentMember R member j node m j) split tracks
            (start beforeCCZ lam C + rank R j node * Rounds) (protocolFourGateSlots lam C)
            (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)))
          (start beforeCCZ lam C + rank R j node * Rounds) Rounds a common) (Vfy.msgBound (commonInput lam C)) := hw
    rw [if_neg hw',if_neg hw]


end

end QSampVerif.HNTest.NativeMeasurement
