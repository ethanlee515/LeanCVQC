import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualHigh
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadTelescope
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighCellAverage
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideTransport

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
variable (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : Roots R → CCZPublicMembers (D lam C)) (j : Roots R) (node : CCZTreeNode (D lam C))
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev clock := beforeCCZ.rounds (commonInput lam C)+rank R j node*Rounds
variable (tape : Pick → List Bool) (hTape : ∀ o, (tape o).length = R.roster.length)
private abbrev run (o : Pick) := R.withSecrets R.π (tape o) (hTape o)
private abbrev Actual (o : Pick) := OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  (run R tape hTape o) place order slots member (rank R j node)
variable (family : ∀ o : Pick, Option (Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R place order slots member j node tape hTape o))
variable (state : Transcript) (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : Clear R)
variable (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
variable (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) (leaf : Leaf R)
variable (a : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds) (m : Pick)
variable (q : Mask (V lam C)) (s : Syn (V lam C) × Syn (V lam C)) (d : OriginalDecoderPauliTape (V lam C))

private abbrev chosen := currentMember R member j node m
private abbrev PadBefore := R.originalCCZForestSlots lam C (rank R j node) (chosen R member j node m) → Pad (Positions (V lam C))
private abbrev PadAfter := R.originalCCZForestSlots lam C (rank R j node+1) (chosen R member j node m) → Pad (Positions (V lam C))

/-- The high cell of the actual original prefix for one choice of the
private current order. If the prefix is absent, its read is zero. -/
def originalForestActualHighByOrder (o : Pick) : Output lam C :=
  match family o with
  | none => 0
  | some A => OriginalForestActualFamily.highCell (R := run R tape hTape o) (P := P) (beforeCCZ := beforeCCZ) (place := place) (orders := order) (slots := slots) spec member j node A
      (R.rootAt j).layout state G clear fresh retired blank leaf a m q s d

theorem originalForestActualHighByOrder_nonneg (o : Pick) (y : Qubits (compiledTargetCircuit lam C).outW.length) :
    0 ≤ (originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
      a m q s d o y).re := by
  cases h : family o with
  | none => simp only [originalForestActualHighByOrder,h,Pi.zero_apply,Complex.zero_re,le_refl]
  | some A =>
    simp only [originalForestActualHighByOrder,h]
    have hPos := OriginalForestActualFamily.highCell_nonneg (R := run R tape hTape o) (P := P) (beforeCCZ := beforeCCZ)
      (place := place) (orders := order) (slots := slots) spec member j node A (R.rootAt j).layout state G clear fresh retired blank leaf
      a m q s d y
    exact hPos

theorem originalForestActualHighByOrder_eq_zero_of_short (o : Pick)
    (hShort : P.steps.length < clock (beforeCCZ := beforeCCZ) R j node+154) :
    originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
      a m q s d o = 0 := by
  cases h : family o with
  | none => simp only [originalForestActualHighByOrder,h]
  | some A =>
    simp only [originalForestActualHighByOrder,h]
    have hZero := OriginalForestActualFamily.highCell_eq_zero_of_short (R := run R tape hTape o) (P := P) (beforeCCZ := beforeCCZ)
      (place := place) (orders := order) (slots := slots) spec member j node A (R.rootAt j).layout state G clear fresh retired blank leaf
      a m q s d hShort
    exact hZero

/-- The original stopped reader on an optional admitted prefix has
exactly the raw and Pauli contributions used by the current mean. -/
theorem originalForestActualStoppedOn_highByOrder_total (o : Pick) :
    (∑ y, (originalForestActualStoppedOn (R := run R tape hTape o) (P := P) spec member j node (family o)
      state G clear fresh retired blank leaf y).re) =
      ∑ m : Pick, ∑ a : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds,
        ∑ q : Mask (V lam C), ∑ s : Syn (V lam C) × Syn (V lam C), ∑ d : OriginalDecoderPauliTape (V lam C), ∑ y,
          (originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
            a m q s d o y).re := by
  cases h : family o with
  | none => simp only [originalForestActualStoppedOn,originalForestActualHighByOrder,h,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
  | some A =>
    simp only [originalForestActualStoppedOn,originalForestActualHighByOrder,h]
    have hSum := OriginalForestActualFamily.highRead_total (R := run R tape hTape o) (P := P) (beforeCCZ := beforeCCZ)
      (place := place) (orders := order) (slots := slots) spec member j node A (R.rootAt j).layout state G clear fresh retired blank leaf
    exact hSum

private theorem selectedOrders (o : Pick)
    (A : Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) R place order slots member j node tape hTape o)
    (p : PadBefore R member j node m) :
    FourRosterReplay.secrets ((selectedFamily (run R tape hTape o) member j node A.family m).witness p).layout.tapes = tape o := by
  let T := run R tape hTape o
  let B := selectedFamily T member j node A.family m
  let E := selectedPadEquiv T member j node lam C m
  have hW : B.witness p = A.family.witness (E.symm p) :=
    (congrArg B.witness (E.apply_symm_apply p).symm).trans
      (selectedFamily_witness T member j node A.family m (E.symm p))
  rw [show (selectedFamily (run R tape hTape o) member j node A.family m).witness p = _ from hW]
  exact (A.tape _).symm.trans (A.order _)

/-- The original local first-high mass with the actual positive
continuation in each independently sampled current order. Earlier
acceptance can change which families are present. -/
def OriginalForestActualHighOrderSpec
    (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n) (bad : Fin 14) : Prop :=
  let k := rank R j node
  let v := V lam C
  let cap := Vfy.msgBound (commonInput lam C)
  let members := chosen R member j node m
  let Q := (R.rootAt j).layout
  let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members)
  let next := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) members)
  let outside := R.originalCCZForestPlaceOn geom (R.OriginalCCZForestOutside (lam := lam) (C := C) members j node)
  let ξ := R.originalCCZForestExterior all retired blank
  let cmd := Q.originalCCZSelectedNodeNext node (members j) split tracks (clock (beforeCCZ := beforeCCZ) R j node)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) cap
  let F := NativePacketPathFields.adaptive P cmd (clock (beforeCCZ := beforeCCZ) R j node) Rounds a state
  (∀ o i g, (tape o).getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false = o i g) →
  (∀ o o' (i : Roots R) n (u : CCZPreparedAuxJob), (i,n) ≠ (j,node) →
    let t := auxJob (before := (R.rootAt i).before) (after := (R.rootAt i).after) n u
    (tape o).getD t.val false = (tape o').getD t.val false) →
  R.OriginalCCZForestClearInvariant leaf k clear → R.originalCCZNodeBadIndex leaf j node = some bad →
  (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (members i)
    (R.originalCCZTreePrefix k i) (retired i)) →
  (∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
  (∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place)) →
  (∀ (i : Roots R) a u, geom (.inl (i,a),u) = (R.rootAt i).layout.place (a,u)) →
  (∀ a u, geom (.inr a,u) = fresh (a,u)) →
  (∀ z : Qubits (Pprep lam C).n, ξ (ambientPacketBasis all z).2 = (∏ i : Roots R, retired i z) * blank z) →
  Disjoint (Set.range (Q.fullBankPlace node (members j))) (Set.range outside) →
  Set.range all = Set.range (Q.fullBankPlace node (members j)) ∪ Set.range outside →
  Set.range next = Set.range (Q.originalNodeDecoderActivePlace node (members j)) ∪ Set.range outside →
  (∀ z ∈ node.retiredNodePackets (members j), ∀ u, Q.place (z,u) ∉ Set.range next) →
  (Fintype.card Pick : ℝ)⁻¹ * ∑ o, ∑ y,
    (originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
      a m q s d o y).re ≤
    if originalNodeHighUnchecked v split bad q s d R.π then
      (Fintype.card Pick : ℝ)⁻¹ * ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap F q s d all next ξ G i l
    else 0

/-- The actual independent current-order mean at a literal original
node satisfies the physical first-high budget. -/
theorem originalForestActualHighByOrder_le
    (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n) (bad : Fin 14) :
    OriginalForestActualHighOrderSpec R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
      a m q s d geom bad := by
  delta OriginalForestActualHighOrderSpec
  intro k v cap members Q all next outside ξ cmd F hCurrent hAux hClear hBad hRet hBlank hFresh hPlace hFreshGeom hξ
    hApart hAll hNext hRetired
  by_cases hPresent : ∃ o A, family o = some A
  · obtain ⟨o₀,A₀,h₀⟩ := hPresent
    let S := run R tape hTape o₀
    let L := selectedFamily S member j node A₀.family m
    let z : PadBefore R member j node m := fun _ => ⟨0,0⟩
    let T := PadAfter R member j node m
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) members j node
    let W := onNode S members j node L z a
    let ψ (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
    let out := pureNodeOutside S members j node L z slots clear order fresh retired blank
    let observer (o : Pick)
        (A : Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
          (offset := offset) (split := split) (tracks := tracks) R place order slots member j node tape hTape o) :=
      OriginalForestActualFamily.nodeCell (R := run R tape hTape o) (P := P)
        (beforeCCZ := beforeCCZ) (place := place) (orders := order) (slots := slots) spec member j node A a m
    let readAt (o : Pick) (t : T) : {f : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Output lam C //
        NativeAcceptedOutputLinear.Positive (P := P) f} :=
      match family o with
      | none => ⟨0,by
          intro ρ hρ
          refine ⟨fun _ => by simp,?_⟩
          simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).1⟩
      | some A => ⟨(observer o A).read t,(observer o A).positive t⟩
    let read (o : Pick) (t : T) := (readAt o t).val
    let actual := originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf a m q s d
    have hBoundary (o : Pick) (A : Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank)
        (retained := retained) (offset := offset) (split := split) (tracks := tracks) R place order slots member j node tape hTape o) :
        (selectedFamily (run R tape hTape o) member j node A.family m).HasGeometry := by
      let E := selectedPadEquiv (run R tape hTape o) member j node lam C m
      let M := selectedFamily (run R tape hTape o) member j node A.family m
      intro p
      have hW : M.witness p = A.family.witness (E.symm p) :=
        (congrArg M.witness (E.apply_symm_apply p).symm).trans
          (selectedFamily_witness (run R tape hTape o) member j node A.family m (E.symm p))
      rw [show M.witness p = _ from hW]
      exact A.geometry _
    have hL : L.HasGeometry := hBoundary o₀ A₀
    have hCodeAt (o : Pick)
        (A : Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
          (offset := offset) (split := split) (tracks := tracks) R place order slots member j node tape hTape o)
        (p : PadBefore R member j node m) :
        ((selectedFamily (run R tape hTape o) member j node A.family m).witness p).layout.perm = flatTrapPermutation R.π := by
      let U := run R tape hTape o
      let E := selectedPadEquiv U member j node lam C m
      let M := selectedFamily U member j node A.family m
      have hW : M.witness p = A.family.witness (E.symm p) :=
        (congrArg M.witness (E.apply_symm_apply p).symm).trans (selectedFamily_witness U member j node A.family m (E.symm p))
      rw [show (selectedFamily (run R tape hTape o) member j node A.family m).witness p = _ from hW]
      exact (A.data _).view.perm.trans (congrArg flatTrapPermutation (A.geometry _).perm.symm)
    have hCode (p : PadBefore R member j node m) : (L.witness p).layout.perm = flatTrapPermutation S.π :=
      hCodeAt o₀ A₀ p
    have hOutside := pureNodeOutside_supported S members j node Q rfl L hL z slots clear order fresh retired blank hFresh hRet hBlank
    have hRead (o : Pick) (t : T) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef) :
        (∑ y, (read o t ρ y).re) ≤ ρ.trace.re :=
      ((readAt o t).property ρ hρ).2
    letI : Fintype T := Fintype.ofFinite _
    have hActual (o : Pick) : actual o =
        if NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d (some bad) then
          (Fintype.card T : ℂ)⁻¹ • ∑ t : T,
            Q.originalNodePauliReadout node (members j) split tracks R.π cap F q s d G (D t).1 ψ (out (D t).2) (read o t)
              (fun b => ∀ i, members j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i))
        else 0 := by
      cases hOpt : family o with
      | none => simp only [actual,originalForestActualHighByOrder,hOpt,read,readAt,originalNodePauliReadout,LinearMap.zero_apply,ite_self,
          Finset.sum_const_zero,smul_zero]
      | some A =>
        let U := run R tape hTape o
        let M := selectedFamily U member j node A.family m
        let K := M.reorder (tape o₀) (hTape o₀)
        have hM : M.HasGeometry := hBoundary o A
        have hCodeM (p : PadBefore R member j node m) : (K.witness p).layout.perm = flatTrapPermutation S.π :=
          hCodeAt o A p
        have hSame := pureNodeOutside_eq_of_outsideOrders S members j node L K slots z clear order fresh retired blank leaf geom
          (fun p i => replayBlock_place_eq L hL slots p i)
          (fun p i => replayBlock_place_eq M hM slots p i)
          hClear hCode hCodeM
          (fun p => (selectedOrders R place order slots member j node tape hTape m o₀ A₀ p).trans
            (selectedOrders R place order slots member j node tape hTape m o₀ A₀ z).symm)
          (fun p => (selectedOrders R place order slots member j node tape hTape m o A p).trans
            (selectedOrders R place order slots member j node tape hTape m o A z).symm)
          hPlace hFreshGeom hξ (fun i n u hn => by
            dsimp only
            rw [show FourRosterReplay.secrets (L.witness z).layout.tapes = tape o₀ from
              selectedOrders R place order slots member j node tape hTape m o₀ A₀ z]
            rw [show FourRosterReplay.secrets (K.witness z).layout.tapes = tape o from
              selectedOrders R place order slots member j node tape hTape m o A z]
            exact hAux o₀ o i n u hn)
        have hOut (p : R.OriginalCCZForestOutside (lam := lam) (C := C) members j node → Pad (Positions v)) :
            pureNodeOutside U members j node M z slots clear order fresh retired blank p = out p := by
          have hMove := pureNodeOutside_reorder (R := U) (member := members) j node M (tape o₀) (hTape o₀)
            z slots clear order fresh retired blank p
          exact hMove.symm.trans (hSame p).symm
        have hEq := OriginalForestActualFamily.highCell_eq_on_currentOrder (R := U) (P := P) (beforeCCZ := beforeCCZ) (place := place) (orders := order) (slots := slots) spec member j node A Q state
          G clear fresh retired blank leaf a m q s d o (hCurrent o)
        dsimp only at hEq
        simp only [actual,originalForestActualHighByOrder,hOpt,read,readAt]
        refine hEq.trans ?_
        rw [show U.originalCCZNodeBadIndex leaf j node = some bad from hBad]
        let FU := NativePacketPathFields.adaptive P
          (Q.originalCCZSelectedNodeNext node (currentMember U member j node m j) split tracks
            (clock (beforeCCZ := beforeCCZ) U j node) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) cap)
          (clock (beforeCCZ := beforeCCZ) U j node) Rounds a state
        have hF : FU = F := rfl
        change (if NativeCCZRun.originalCCZForestVisibleWidth v FU cap ∧ ¬originalCCZNodeLow v split q s d (some bad) then _ else 0) = _
        rw [hF]
        by_cases hh : NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d (some bad)
        · simp only [if_pos hh]
          apply congrArg ((Fintype.card T : ℂ)⁻¹ • ·)
          refine Finset.sum_congr rfl fun t _ => ?_
          exact congrArg (fun η => Q.originalNodePauliReadout node (members j) split tracks R.π cap F q s d G (D t).1 ψ η
            ((observer o A).read t)
            (fun b => ∀ i, members j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i))) (hOut (D t).2)
        · simp only [if_neg hh]
    exact originalCCZForestHighCellAverage_le S members j node Q L z slots clear order fresh retired blank leaf geom F q s d G bad
      (originalNativeUseAux (W.oldKeys.1 bad)) W.oldKeys W.order read actual
      hL hClear hCode (fun p => (selectedOrders R place order slots member j node tape hTape m o₀ A₀ p).trans
        (selectedOrders R place order slots member j node tape hTape m o₀ A₀ z).symm)
      hPlace hFreshGeom hξ hOutside hApart hAll hNext hRetired hBad hRead hActual
  · have hNone (o : Pick) : family o = none := by
      cases h : family o with
      | none => rfl
      | some A => exact (hPresent ⟨o,A,h⟩).elim
    simp only [originalForestActualHighByOrder,hNone,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero,mul_zero]
    split
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        Q.originalNodeLiteralPlacedCharge_nonneg node (members j) split tracks cap F q s d all next ξ G i l)
    · exact le_rfl

end

end QSampVerif.HNTest.NativeMeasurement
