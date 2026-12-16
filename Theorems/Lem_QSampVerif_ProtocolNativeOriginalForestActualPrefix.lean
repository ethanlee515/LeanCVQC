import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestLowStep
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHiddenState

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

/-- An actual family records a genuine boundary for each surviving
original pad assignment and the private order word common to that
family. -/
structure OriginalForestActualFamily (member : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) where
  family : Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R member k
  geometry : family.HasGeometry
  data : ∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (family.witness p) (family.fresh p)
  tape : ∀ p, (family.witness p).run.orders = secrets (family.witness p).layout.tapes
  fixedTape : ∀ p q, secrets (family.witness p).layout.tapes = secrets (family.witness q).layout.tapes
  order : ∀ p, (family.witness p).run.orders = R.orders

/-- Runtime witnesses needed to synthesize the authentic positive
reader on each literal node. -/
structure OriginalForestActualRuntime where
  outputNodup : C.outW.Nodup
  contextSpec : TargetFrontContextSpec prior.rounds bank context
  seedSpec : TargetInitialFromViewSpec context seed
  runtime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks
  depth : 0 < D lam C
  offsetEq : offset (commonInput lam C) = unary (offset (commonInput lam C)).length
  acceptsPrior : ∀ tape tr, let x := commonInput lam C
    (Vfy.output (Vfy.view x tape tr)).isSome = true →
    (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true
  useWidth : ∀ n, (cczUseReadWord n).length*(3*7^V lam C) ≤ protocolFourReportSlots lam C
  syndromeWidth : 36*(3*7^V lam C) ≤ protocolFourReportSlots lam C
  bellWidth : 2*(3*7^V lam C) ≤ protocolFourReportSlots lam C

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

/-- The actual node cell contains its original native continuation
and its genuine successor when the raw reply and disclosure admit. -/
def OriginalForestActualFamily.nodeCell :
    OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node A.family place orders slots a m :=
  originalForestPositiveNodeCell R member j node A.family place orders slots spec.outputNodup spec.contextSpec spec.seedSpec
    spec.runtime spec.depth spec.offsetEq spec.acceptsPrior spec.useWidth spec.syndromeWidth spec.bellWidth
    A.data A.geometry A.order a m

/-- Extend an actual family at the boundary of an admitted node. Its
private order table is exactly the one already used by the run. -/
theorem OriginalForestActualFamily.admitted_next
    (h : (OriginalForestActualFamily.nodeCell spec member j node A a m).admitted R member j node A.family place orders slots) :
    let chosen := currentMember R member j node m
    let k := rank R j node+1
    let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
    ∃ T : Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) chosen k,
      ReplaysNode R chosen j node (selectedFamily R member j node A.family m) T.family a ∧
      ∀ p, let W := T.family.witness p
        let clock := start beforeCCZ lam C + k*Rounds
        let remain := prior.rounds (commonInput lam C)-clock+(targetReadRounds lam C).length
        cell.read p = nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) clock remain W.prior := by
  intro chosen k cell
  obtain ⟨T,hReplay,hGeom,hData,hTape,hFixed,hRead⟩ := cell.admittedStep R member j node A.family place orders slots a m
    h A.geometry A.tape A.fixedTape
  let B := selectedFamily R member j node A.family m
  let E := selectedPadEquiv R member j node lam C m
  have hOrder (q : R.originalCCZForestSlots lam C (rank R j node) chosen → Pad (Positions (V lam C))) :
      (B.witness q).run.orders = R.orders := by
    have hw : B.witness q = A.family.witness (E.symm q) :=
      (congrArg B.witness (E.apply_symm_apply q).symm).trans (selectedFamily_witness R member j node A.family m (E.symm q))
    rw [hw]
    exact A.order _
  exact ⟨⟨T,hGeom,hData,hTape,hFixed,hReplay.sameOrder hOrder⟩,hReplay,hRead⟩

/-- Retain the actual next pad family of a disclosed node precisely
when the original raw path admits. -/
def OriginalForestActualFamily.next? :
    Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      (currentMember R member j node m) (rank R j node+1)) :=
  let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
  if h : cell.admitted R member j node A.family place orders slots then
    some (OriginalForestActualFamily.admitted_next spec member j node A a m h).choose
  else none

/-- Move an actual pad family through the selected original node,
preserving its genuine successor or recording rejection. -/
def originalForestActualAdvance
    (state : R.OriginalCCZForestVisibleState P) (leaf : Leaf R) (k : ℕ) (hk : k < R.nodes)
    (prev : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member k))
    (a : OriginalCCZVisibleCell (V lam C) P (start beforeCCZ lam C) k) :
    let next := NativeCCZRun.originalCCZForestVisibleStep split tracks (start beforeCCZ lam C)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf k hk state a
    Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      next.member (k+1)) := by
  intro visibleNext
  let address := R.literalForestNodeEquiv.symm ⟨k,hk⟩
  have hr : rank R address.1 address.2 = k := congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,hk⟩)
  let AType (m : Roots R → CCZPublicMembers (D lam C)) (n : ℕ) :=
    Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) m n)
  let old : AType state.member (rank R address.1 address.2) := cast (congrArg (AType state.member) hr.symm) prev
  let raw : Path P (start beforeCCZ lam C + rank R address.1 address.2*Rounds) Rounds := hr.symm ▸ a.1
  let next := old.bind fun B => OriginalForestActualFamily.next? spec state.member address.1 address.2 B raw a.2.1
  have hMember : visibleNext.member = currentMember R state.member address.1 address.2 a.2.1 :=
    NativeCCZRun.originalCCZForestVisibleStep_member split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf k hk state a
  exact cast (congrArg₂ (fun m n => AType m (n+1)) hMember.symm hr) next

/-- A complete original visible prefix carries a genuine occupied-pad
family exactly along the branch that continues to be admitted. -/
def originalForestActualPrefix
    (splitState : R.OriginalCCZForestVisibleState P) (leaf : Leaf R)
    (initial : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0)) :
    (k : ℕ) → (p : Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P k) →
    Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      (R.originalCCZForestVisibleState split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
        (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState k p).member k)
  | 0, () => initial
  | k+1, (p,a) => by
    by_cases hk : k < R.nodes
    · let state := R.originalCCZForestVisibleState split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
        (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState k p
      simpa only [NativeCCZRun.originalCCZForestVisibleState,dif_pos hk] using
        originalForestActualAdvance spec state leaf k hk (originalForestActualPrefix splitState leaf initial k p) a
    · exact none

/-- Evaluate the actual original suffix from a physically carried
operator, retired word, and normalized clear forest on the exact
independent pad family. -/
def originalForestActualReadOn
    (k : ℕ) (chosen : Roots R → CCZPublicMembers (D lam C))
    (family : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) chosen k))
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) :
    Qubits (compiledTargetCircuit lam C).outW.length → ℂ :=
  let st := start beforeCCZ lam C
  let v := V lam C
  let x := commonInput lam C
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let clock := st+k*Rounds
  let remain := prior.rounds x-clock+(targetReadRounds lam C).length
  let Tape := R.originalCCZForestSlots lam C k chosen → Pad (Positions v)
  letI : Fintype Tape := Fintype.ofFinite _
  match family with
  | none => 0
  | some A =>
    (Fintype.card Tape : ℂ)⁻¹ • ∑ t : Tape,
      let W := A.family.witness t
      let input := G *ᵥ R.originalCCZForestPureKet W.layout A.family.originalJobs k chosen
        g r slots clear (occupiedPadValue t) orders fresh retired blank
      nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) clock remain W.prior (amplitudeDensity input)

/-- The native accepted suffix at an actual visible and strict clear
prefix, evaluated on its original independent surviving pad table. -/
def originalForestActualRead
    (leaf : Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) (base : H → Clear R) (fallback : RegisterBasis (V lam C) 3 → ℂ)
    (k : ℕ) (p : Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P k)
    (h : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H k p) :
    Qubits (compiledTargetCircuit lam C).outW.length → ℂ :=
  let st := start beforeCCZ lam C
  let cap := Vfy.msgBound (commonInput lam C)
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
  let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
  originalForestActualReadOn k state.member (originalForestActualPrefix spec splitState leaf initial k p)
    state.operator clear fresh state.retired blank

/-- The actual low Pauli cell is the exact weighted read on the next
original family, with zero read when the original raw path rejects. -/
theorem OriginalForestActualFamily.lowRead {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (V lam C) (D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (common : Transcript) (hCommon : common.length = (start beforeCCZ lam C+rank R j node*Rounds))
    (clear : Roots R → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (rank R j node) i) (retired i))
    (hBlank : ∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (q : Mask (V lam C)) (s : Syn (V lam C) × Syn (V lam C)) (d : OriginalDecoderPauliTape (V lam C))
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (bad : Option (Fin 14))
    (hClean : ∀ i, bad = some i → ∀ a ≠ i, clear j (node.childSource a) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (hLow : originalCCZNodeLow (V lam C) split q s d bad)
    (aux : UseAuxiliaryPads (Pad (Positions (V lam C)))) (opened : OriginalNodeOpenedKeys (V lam C))
    (nodeOrder : Fin 14 → Fin 3 → Bool)
    (fallback : RegisterBasis (V lam C) 3 → ℂ) (hFallback : nativePlainMass fallback = 1) :
    let x := commonInput lam C
    let v := V lam C
    let cap := Vfy.msgBound x
    let k := rank R j node
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let chosen := currentMember R member j node m
    let B := selectedFamily R member j node A.family m
    let z : R.originalCCZForestSlots lam C k chosen → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W := onNode R chosen j node B z a
    let command := Q.originalCCZSelectedNodeNext node (chosen j) split tracks ((start beforeCCZ lam C+rank R j node*Rounds)) g r cap
    let F := NativePacketPathFields.adaptive P command ((start beforeCCZ lam C+rank R j node*Rounds)) Rounds a common
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tail := originalPlacedTailReports v cap F
    let M := Q.originalCCZNodeRetainedOperator node (chosen j) split tracks cap F q s d G bad
    let K (i : Inactive v) (l : SyndromeRetiredBank v) (a : Alt v) :=
      Q.originalNodeFrontierAmbientOperator node (chosen j) split tracks records tail M i l a
    let child (w : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (w i)
    let cc (i : Fin 14) := clear j (node.childSource i)
    let weight := originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d cc W.selected (bad := bad)
    let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d cc fallback (bad := bad)
    let clear' (h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad) := Function.update clear j
      (Function.update (clear j) (.inr node) (parent h))
    let retired' (i : Inactive v) (l : SyndromeRetiredBank v) :=
      R.originalCCZForestRetiredUpdate chosen j node Q split tracks retired (records,tail,i,l)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) chosen j node
    let out := pureNodeOutside R chosen j node B z slots clear orders fresh retired blank
    let TPad := R.originalCCZForestSlots lam C (k+1) chosen → Pad (Positions v)
    letI : Fintype TPad := Fintype.ofFinite _
    let inv := (Fintype.card TPad : ℂ)⁻¹
    let next := OriginalForestActualFamily.next? spec member j node A a m
    let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
    inv • (∑ p : TPad,
      Q.originalNodePauliReadout node (chosen j) split tracks R.π cap F q s d G (D p).1 child (out (D p).2) (cell.read p) W.selected) =
    ∑ h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad, (↑(weight h) : ℂ) • ∑ i, ∑ l, ∑ b,
      originalForestActualReadOn (k+1) chosen next (K i l b) (clear' h) fresh (retired' i l) blank := by
  intro x v cap k g r chosen B z W command F raw records tail M K child cc weight parent clear' retired' D out TPad
  letI : Fintype TPad := Fintype.ofFinite _
  intro inv next cell
  by_cases ha : cell.admitted R member j node A.family place orders slots
  · let T := (OriginalForestActualFamily.admitted_next spec member j node A a m ha).choose
    obtain ⟨hReplay,hRead⟩ := (OriginalForestActualFamily.admitted_next spec member j node A a m ha).choose_spec
    have hh := cell.lowStep R member j node A.family place orders slots a m A.geometry A.data A.fixedTape Q hChart
      common hCommon clear fresh retired blank hFresh hRet hBlank q s d G bad hClean hLow aux opened nodeOrder fallback hFallback
      T.family hReplay hRead
    have hn : next = some T := dif_pos ha
    rw [hn]
    exact hh.2
  · have hn : next = none := dif_neg ha
    have hz (p : TPad) : cell.read p = 0 := cell.zero_of_not_admitted ha p
    rw [hn]
    simp only [originalForestActualReadOn,originalNodePauliReadout,hz,LinearMap.zero_apply,ite_self,
      Finset.sum_const_zero,smul_zero]


end

end QSampVerif.HNTest.NativeMeasurement
