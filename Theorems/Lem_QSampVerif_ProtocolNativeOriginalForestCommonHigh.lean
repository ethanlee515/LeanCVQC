import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestHighOrder
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighIntegration

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
variable (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (fresh : Fresh lam C (Pprep lam C).n)
variable (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
variable (slots : Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (targetOrder : TargetCCZIndex lam C × Fin 3 → Bool) (otherOrder : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (state : R.OriginalCCZForestVisibleState P) (j : Roots R) (node : CCZTreeNode (D lam C))
private abbrev geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev clock := beforeCCZ.rounds (commonInput lam C)+rank R j node*Rounds
private abbrev Orders := Fin R.nodes → Pick
private abbrev E := NativeCCZRun.originalCCZForestOrderWindow (R.literalForestNodeEquiv (j,node)).isLt
private abbrev codeRun (π : Code (V lam C)) := R.withSecrets π R.orders R.orderLength

/-- Rebuild the actual private preparation order word from the
chronological CCZ order and its independent remaining fields. -/
def originalForestCommonOrderWord (a : Orders R) : List Bool :=
  List.ofFn ((originalForestTargetDecodedOrderFields lam C).symm
    ((R.originalCCZForestChronologicalOrders hJobs).symm a,targetOrder,otherOrder))

include hLength in
private theorem wordLength (a : Orders R) : (originalForestCommonOrderWord R hJobs targetOrder otherOrder a).length = R.roster.length := by
  unfold originalForestCommonOrderWord
  rw [List.length_ofFn]
  exact hLength

private abbrev actualRun (π : Code (V lam C)) (a : Orders R) :=
  R.withSecrets π (originalForestCommonOrderWord R hJobs targetOrder otherOrder a) (wordLength R hJobs hLength targetOrder otherOrder a)

/-- The actual optional boundary on one common visible chart and one
original private code and complete order table. -/
abbrev OriginalForestCommonHighFamily (π : Code (V lam C)) (a : Orders R) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    (actualRun R hJobs hLength targetOrder otherOrder π a) B.place (fun i g => targetOrder (i,g)) slots state.member (rank R j node)

variable (H : Code (V lam C) → Type*) [∀ π, Fintype (H π)]
variable (family : ∀ (π : Code (V lam C)), H π → ∀ (a : Orders R), Option
  (OriginalForestCommonHighFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    R B hJobs hLength slots targetOrder otherOrder state j node π a))
variable (recover : (π : Code (V lam C)) → H π → Fin (rank R j node) → Pick)
variable (weight : (π : Code (V lam C)) → H π → ℝ)
variable (actualWeight : (π : Code (V lam C)) → H π → Orders R → ℝ)
variable (clear : (π : Code (V lam C)) → H π → Clear R)
variable (blank : QState (Pprep lam C).n) (leaf : Leaf R)

/-- The original stopped read from the common visible node, still
using the genuine native suffix on each actual admitted family. -/
def originalForestCommonStopped (y : Output lam C) : ℝ :=
  R.originalCCZForestHighPrefixRead j node H recover actualWeight
    (fun π h a y => (originalForestActualStoppedOn (R := actualRun R hJobs hLength targetOrder otherOrder π a) (P := P)
      (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
      spec state.member j node (family π h a) state.prior state.operator (clear π h) fresh state.retired blank leaf y).re) y

private def stoppedCell (m : Pick) (raw : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds)
    (q : Mask (V lam C)) (s : Syn (V lam C) × Syn (V lam C)) (d : OriginalDecoderPauliTape (V lam C))
    (π : Code (V lam C)) (h : H π) (a : Orders R) : Output lam C → ℂ :=
  match family π h a with
  | none => 0
  | some A => OriginalForestActualFamily.highCell (R := actualRun R hJobs hLength targetOrder otherOrder π a) (P := P)
      (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
      spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d

/-- The stopped read on the actual common visible node is nonnegative
under its inherited nonnegative original hidden weights. -/
theorem originalForestCommonStopped_nonneg (hWeight : ∀ π h a, 0 ≤ actualWeight π h a) (y : Output lam C) :
    0 ≤ originalForestCommonStopped R B hJobs hLength fresh slots spec targetOrder otherOrder state j node H family recover
      actualWeight clear blank leaf y := by
  unfold originalForestCommonStopped NativeCCZRun.originalCCZForestHighPrefixRead
  dsimp only
  apply mul_nonneg (by positivity)
  refine Finset.sum_nonneg fun π _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun h _ => ?_)
  split
  · apply mul_nonneg (hWeight π h a)
    cases hOpt : family π h a with
    | none => simp only [originalForestActualStoppedOn,Pi.zero_apply,Complex.zero_re,le_refl]
    | some A =>
      simp only [originalForestActualStoppedOn,OriginalForestActualFamily.highRead,Finset.sum_apply,Complex.re_sum]
      refine Finset.sum_nonneg fun raw _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun q _ =>
        Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun d _ => ?_
      exact OriginalForestActualFamily.highCell_nonneg (R := actualRun R hJobs hLength targetOrder otherOrder π a) (P := P)
        (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
        spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d y
  · exact le_rfl

/-- The actual stopped read on a common visible original node draws
its current high mass from the shared physical reference. -/
def OriginalForestCommonStoppedMassSpec : Prop :=
  let k := rank R j node
  let all := R.originalCCZForestPlaceOn (geom R B hJobs hRoster fresh hFresh) (R.originalCCZForestSlots lam C k state.member)
  (∀ π, (∀ h, 0 ≤ weight π h) ∧ ∑ h, weight π h ≤ 1) →
  (∀ π h a, actualWeight π h a ≤ weight π h) →
  (∀ π h, (codeRun R π).OriginalCCZForestClearInvariant leaf k (clear π h)) →
  (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i) (R.originalCCZTreePrefix k i) (state.retired i)) →
  (∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
  SupportedAwayFrom (Set.range all) blank →
  (∑ y, originalForestCommonStopped R B hJobs hLength fresh slots spec targetOrder otherOrder state j node H family recover actualWeight clear blank leaf y) ≤
    if clock (beforeCCZ := beforeCCZ) R j node+154 ≤ P.steps.length then
      ((Fintype.card Pick : ℝ)⁻¹)^k * ((2/3 : ℝ)^(3^(V lam C))*R.originalCCZForestVisibleBudget P
        (geom R B hJobs hRoster fresh hFresh) k state blank)
    else 0

/-- Bound the stopped high mass of the genuine original families at
one common visible prefix, using the recovered earlier orders and
the common clear-weight envelope for each private code. -/
theorem originalForestCommonStopped_le :
    OriginalForestCommonStoppedMassSpec R B hJobs hRoster hLength fresh hFresh slots spec targetOrder otherOrder state j node H family
      recover weight actualWeight clear blank leaf := by
  delta OriginalForestCommonStoppedMassSpec
  intro k all hWeight hDom hClear hRet hBlank hBlankCut
  let K := E R j node
  let geom := geom R B hJobs hRoster fresh hFresh
  let clock := clock (beforeCCZ := beforeCCZ) R j node
  let cut := (R.literalForestNodeEquiv (j,node)).isLt
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let cap := Vfy.msgBound (commonInput lam C)
  let v := V lam C
  let actual π h a y := (originalForestActualStoppedOn (R := actualRun R hJobs hLength targetOrder otherOrder π a) (P := P)
    (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
    spec state.member j node (family π h a) state.prior state.operator (clear π h) fresh state.retired blank leaf y).re
  let read (m : Pick) (raw : Path P clock Rounds) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
      (π : Code v) (h : H π) (a : Orders R) := ∑ y : Output lam C,
    (stoppedCell R B hJobs hLength fresh slots spec targetOrder otherOrder state j node H family clear blank leaf m raw q s d π h a y).re
  have hSum (π : Code v) (h : H π) (a : Orders R) :
      (∑ y, actual π h a y) = ∑ m : Pick, ∑ raw : Path P clock Rounds, ∑ q : Mask v,
        ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v, read m raw q s d π h a := by
    cases hs : family π h a with
    | none => simp only [actual,originalForestActualStoppedOn,read,stoppedCell,hs,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
    | some A =>
      simp only [actual,originalForestActualStoppedOn,read,stoppedCell,hs]
      have hTotal := OriginalForestActualFamily.highRead_total (R := actualRun R hJobs hLength targetOrder otherOrder π a)
        (P := P) (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
        spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf
      exact hTotal
  have hRead := R.originalCCZForestHighPrefixRead_total (beforeCCZ.rounds (commonInput lam C)) j node H recover actualWeight actual read hSum
  change (∑ y, R.originalCCZForestHighPrefixRead j node H recover actualWeight actual y) ≤ _
  rw [hRead]
  cases hBad : R.originalCCZNodeBadIndex leaf j node with
  | none =>
    have hz (m : Pick) (raw : Path P clock Rounds) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
        (π : Code v) (h : H π) (a : Orders R) : read m raw q s d π h a = 0 := by
      cases hs : family π h a with
      | none => simp only [read,stoppedCell,hs,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
      | some A =>
        simp only [read,stoppedCell,hs]
        have hZero := OriginalForestActualFamily.highCell_eq_zero_of_no_bad
          (R := actualRun R hJobs hLength targetOrder otherOrder π a) (P := P) (beforeCCZ := beforeCCZ)
          (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
          spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d hBad
        simp only [hZero,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
    simp only [NativeCCZRun.originalCCZForestHighPrefixMass,hz,mul_zero,ite_self,Finset.sum_const_zero]
    split
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (R.originalCCZForestVisibleBudget_nonneg geom blank k state))
    · exact le_rfl
  | some bad =>
    have hEmpty (m : Pick) (raw : Path P clock Rounds) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
        (π : Code v) (h : H π) (a : Orders R) (hShort : P.steps.length < clock+154) : read m raw q s d π h a = 0 := by
      cases hs : family π h a with
      | none => simp only [read,stoppedCell,hs,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
      | some A =>
        simp only [read,stoppedCell,hs]
        have hZero := OriginalForestActualFamily.highCell_eq_zero_of_short
          (R := actualRun R hJobs hLength targetOrder otherOrder π a) (P := P) (beforeCCZ := beforeCCZ)
          (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
          spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d hShort
        simp only [hZero,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
    have hNonneg (m : Pick) (raw : Path P clock Rounds) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
        (π : Code v) (h : H π) (a : Orders R) : 0 ≤ read m raw q s d π h a := by
      cases hs : family π h a with
      | none => simp only [read,stoppedCell,hs,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero,le_refl]
      | some A =>
        simp only [read,stoppedCell,hs]
        refine Finset.sum_nonneg fun y _ => ?_
        have hPos := OriginalForestActualFamily.highCell_nonneg
          (R := actualRun R hJobs hLength targetOrder otherOrder π a) (P := P) (beforeCCZ := beforeCCZ)
          (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
          spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d y
        exact hPos
    have hChart (i : Roots R) : (R.originalCCZReplayBlock B hJobs i).place = (R.rootAt i).layout.place :=
      (R.originalCCZReplayBlock B hJobs i).place_eq_of_roster (R.rootAt i).layout
        ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt i).jobsEq)).trans (hRoster.trans (R.rootAt i).rosterEq.symm))
    have hPoint (m : Pick) (raw : Path P clock Rounds) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
        (π : Code v) (h : H π) (f : Fin (R.nodes-(k+1)) → Pick) :
        (Fintype.card Pick : ℝ)⁻¹ * ∑ o : Pick, read m raw q s d π h (K.symm (recover π h,o,f)) ≤
          if originalNodeHighUnchecked v split bad q s d π then
            (Fintype.card Pick : ℝ)⁻¹ * R.originalCCZForestLiteralHighCharge B hJobs hRoster fresh hFresh
              split tracks (beforeCCZ.rounds (commonInput lam C)) g r cap j node state blank m raw q s d
          else 0 := by
      let S := codeRun R π
      let a (o : Pick) := K.symm (recover π h,o,f)
      let tape (o : Pick) := originalForestCommonOrderWord R hJobs targetOrder otherOrder (a o)
      let lengths (o : Pick) := wordLength R hJobs hLength targetOrder otherOrder (a o)
      let members := currentMember R state.member j node m
      have hRet' (i : Roots R) : (R.rootAt i).layout.TreeResidueSupported (members i)
          (R.originalCCZTreePrefix k i) (state.retired i) :=
        R.originalCCZForestResidue_of_pastMembers k state.member members (currentMember_past R state.member j node m) i _ (hRet i)
      have hRetReplay (i : Roots R) : (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (members i)
          (R.originalCCZTreePrefix k i) (state.retired i) := by
        simpa only [TreeResidueSupported,RetiredAgree,hChart i] using hRet' i
      have hSlots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) k state.member members
        (currentMember_past R state.member j node m)
      have hBlank' : SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members))) blank := by
        rw [← hSlots]
        exact hBlankCut
      have hξ := R.originalCCZForestExterior_at B hJobs hRoster fresh hFresh k cut.le members state.retired blank hRetReplay hBlank'
      let Q := (R.rootAt j).layout
      let Q' := R.originalCCZReplayBlock B hJobs j
      have hBank : Q'.fullBankPlace node (members j) = Q.fullBankPlace node (members j) := by
        unfold fullBankPlace
        rw [hChart j]
      have hActive : Q'.originalNodeDecoderActivePlace node (members j) = Q.originalNodeDecoderActivePlace node (members j) := by
        unfold originalNodeDecoderActivePlace
        rw [hChart j]
      have ⟨hApart,hAll⟩ := R.originalCCZForestPlaceOn_cut B hJobs hRoster fresh hFresh members j node
      have ⟨hNext,hRetired⟩ := R.originalCCZForestPlaceOn_next B hJobs hRoster fresh hFresh members j node
      rw [hBank] at hApart hAll
      rw [hActive] at hNext
      rw [hChart j] at hRetired
      have hC (o : Pick) (i : Fin 14) (t : Fin 3) :=
        originalCCZForestDecodedOrderWord_current R hJobs j node (recover π h) o f targetOrder otherOrder i t
      have hA (o o' : Pick) (i : Roots R) (n : CCZTreeNode (D lam C)) (u : CCZPreparedAuxJob) (hn : (i,n) ≠ (j,node)) :=
        originalCCZForestDecodedOrderWord_aux R hJobs j node (recover π h) o o' f targetOrder otherOrder i n u hn
      have hBound := originalForestActualHighByOrder_le S B.place (fun i g => targetOrder (i,g)) slots spec state.member j node
        tape lengths (fun o => family π h (a o)) state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d geom bad
        hC hA (hClear π h) hBad hRet' hBlank (fun i => by
          rw [show (S.rootAt i).layout.place = (R.rootAt i).layout.place from rfl,← hChart i]
          exact hFresh i)
        (fun i a u => congrArg (fun e : CCZTreePacket (D lam C) × Fin (3*7^v) ↪ Fin (Pprep lam C).n => e (a,u)) (hChart i))
        (fun _ _ => rfl)
        hξ hApart hAll hNext hRetired
      have hCell (o : Pick) : read m raw q s d π h (a o) =
          ∑ y, (originalForestActualHighByOrder S B.place (fun i g => targetOrder (i,g)) slots spec state.member j node
            tape lengths (fun c => family π h (a c)) state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d o y).re := by
        unfold read
        cases hs : family π h (a o) with
        | none => simp only [stoppedCell,originalForestActualHighByOrder,hs]
        | some A => simp only [stoppedCell,originalForestActualHighByOrder,hs]; rfl
      change _ * (∑ o : Pick, read m raw q s d π h (a o)) ≤ _
      simp only [hCell,NativeCCZRun.originalCCZForestLiteralHighCharge]
      exact hBound
    exact R.originalCCZForestHighPrefixMass_le B hJobs hRoster fresh hFresh split tracks (beforeCCZ.rounds (commonInput lam C))
      g r cap j node state blank bad H recover weight actualWeight read (fun π => (hWeight π).1) (fun π => (hWeight π).2)
      hDom hNonneg hEmpty hPoint

end

end QSampVerif.HNTest.NativeMeasurement
