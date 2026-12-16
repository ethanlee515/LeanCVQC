import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualPrefix
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighOrderMean

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n}
variable {place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}

variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : Roots R → CCZPublicMembers (D lam C)) (j : Roots R) (node : CCZTreeNode (D lam C))
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev clock := beforeCCZ.rounds (commonInput lam C)+(rank j node)*Rounds
variable (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R place orders slots member (rank j node))
variable {before after : List PreparationTreeKind}
variable (Q : CCZGlobalPreparationLayout (V lam C) (D lam C) (Pprep lam C).n before after)
variable (common : Transcript)
variable (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : Clear R)
variable (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
variable (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (leaf : Leaf R)
variable (a : Path P (clock (beforeCCZ := beforeCCZ) j node) Rounds) (m : Pick)
variable (q : Mask (V lam C)) (s : Syn (V lam C) × Syn (V lam C)) (d : OriginalDecoderPauliTape (V lam C))

/-- Stop at the actual accepted first-high cell of the original node.
The continuation is the same actual positive reader on the surviving original pad fibre. -/
def OriginalForestActualFamily.highCell : Output lam C :=
  let k := rank j node
  let cap := Vfy.msgBound (commonInput lam C)
  let v := V lam C
  let chosen := currentMember R member j node m
  let B := selectedFamily R member j node A.family m
  let z : R.originalCCZForestSlots lam C k chosen → Pad (Positions v) := fun _ => ⟨0,0⟩
  let W := onNode R chosen j node B z a
  let T := R.originalCCZForestSlots lam C (k+1) chosen → Pad (Positions v)
  letI : Fintype T := Fintype.ofFinite _
  let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) chosen j node
  let F := NativePacketPathFields.adaptive P
    (Q.originalCCZSelectedNodeNext node (chosen j) split tracks (clock (beforeCCZ := beforeCCZ) j node)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) cap)
    (clock (beforeCCZ := beforeCCZ) j node) Rounds a common
  let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
  let child (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
  let out (p : T) := pureNodeOutside R chosen j node B z slots clear orders fresh retired blank (D p).2
  if NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧
      ¬originalCCZNodeLow v split q s d (R.originalCCZNodeBadIndex leaf j node) then
    (Fintype.card T : ℂ)⁻¹ • ∑ p : T,
      Q.originalNodePauliReadout node (chosen j) split tracks R.π cap F q s d G (D p).1 child (out p)
        (cell.read p) W.selected
  else 0

/-- The stopped contribution of a present original family on its
literal raw paths, disclosures, and Pauli tapes. -/
def OriginalForestActualFamily.highRead : Output lam C :=
  ∑ a : Path P (clock (beforeCCZ := beforeCCZ) j node) Rounds, ∑ m : Pick,
    ∑ q : Mask (V lam C), ∑ s : Syn (V lam C) × Syn (V lam C), ∑ d : OriginalDecoderPauliTape (V lam C),
      OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d

/-- Each realized first-high cell already contains a positive
accepted output, including when its actual successor is absent. -/
theorem OriginalForestActualFamily.highCell_nonneg (y : Qubits (compiledTargetCircuit lam C).outW.length) :
    0 ≤ (OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d y).re := by
  unfold OriginalForestActualFamily.highCell
  dsimp only
  split
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    apply mul_nonneg (by positivity)
    refine Finset.sum_nonneg fun p _ => ?_
    apply Q.originalNodePauliReadout_re_nonneg
    exact fun ρ hρ z => (((OriginalForestActualFamily.nodeCell spec member j node A a m).positive p ρ hρ).1 z).1
  · exact le_rfl

/-- The literal Pauli reader uses the current order bits only in its
disclosed-member predicate. A missing final Bell round gives zero. -/
theorem OriginalForestActualFamily.highCell_eq_on_currentOrder
    (o : Pick)
    (hOrder : ∀ i g, R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false = o i g) :
    let k := rank j node
    let cap := Vfy.msgBound (commonInput lam C)
    let v := V lam C
    let chosen := currentMember R member j node m
    let B := selectedFamily R member j node A.family m
    let z : R.originalCCZForestSlots lam C k chosen → Pad (Positions v) := fun _ => ⟨0,0⟩
    let T := R.originalCCZForestSlots lam C (k+1) chosen → Pad (Positions v)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) chosen j node
    let F := NativePacketPathFields.adaptive P
      (Q.originalCCZSelectedNodeNext node (chosen j) split tracks (clock (beforeCCZ := beforeCCZ) j node)
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) cap)
      (clock (beforeCCZ := beforeCCZ) j node) Rounds a common
    let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
    let child (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
    let out (p : T) := pureNodeOutside R chosen j node B z slots clear orders fresh retired blank (D p).2
    letI : Fintype T := Fintype.ofFinite _
    OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d =
      if NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧
          ¬originalCCZNodeLow v split q s d (R.originalCCZNodeBadIndex leaf j node) then
        (Fintype.card T : ℂ)⁻¹ • ∑ p : T,
          Q.originalNodePauliReadout node (chosen j) split tracks R.π cap F q s d G (D p).1 child (out p)
            (cell.read p) (fun b => ∀ i, chosen j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i))
      else 0 := by
  intro k cap v chosen B z T D F cell child out
  letI : Fintype T := Fintype.ofFinite _
  let E := selectedPadEquiv R member j node lam C m
  have hWitness (p : R.originalCCZForestSlots lam C k chosen → Pad (Positions v)) :
      B.witness p = A.family.witness (E.symm p) :=
    (congrArg B.witness (E.apply_symm_apply p).symm).trans
      (selectedFamily_witness R member j node A.family m (E.symm p))
  have hGeo : B.HasGeometry := fun p => by rw [hWitness]; exact A.geometry _
  have hOrders : (B.witness z).run.orders = R.orders := by rw [hWitness]; exact A.order _
  have hSelected := onNode_selected_eq_common R chosen j node B hGeo a z hOrders
  have hKeep : (onNode R chosen j node B z a).selected =
      (fun b => ∀ i, chosen j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)) := by
    funext b
    have ho (i : Fin 14) : (fun g => R.orders.getD
      (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false) = o i := funext (hOrder i)
    exact propext ((hSelected b).trans (by simp only [ho]))
  unfold OriginalForestActualFamily.highCell
  dsimp only
  rw [show (onNode R chosen j node B z a).selected = _ from hKeep]

theorem OriginalForestActualFamily.highCell_eq_zero_of_short
    (hShort : P.steps.length < clock (beforeCCZ := beforeCCZ) j node+154) :
    OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d = 0 := by
  unfold OriginalForestActualFamily.highCell
  dsimp only
  refine if_neg fun h => (Nat.not_le_of_gt hShort) ?_
  exact NativeCCZRun.originalCCZForestVisibleWidth_length (V lam C) P _ _ _ a common h.1

theorem OriginalForestActualFamily.highCell_eq_zero_of_no_bad
    (hBad : R.originalCCZNodeBadIndex leaf j node = none) :
    OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d = 0 := by
  simp only [OriginalForestActualFamily.highCell,hBad,originalCCZNodeLow,not_true,and_false,if_false]

/-- The stopped mass is the sum of the actual original selected high
cells in the disclosure order used by the literal budget. -/
theorem OriginalForestActualFamily.highRead_total :
    (∑ y, (OriginalForestActualFamily.highRead spec member j node A Q common G clear fresh retired blank leaf y).re) =
      ∑ m : Pick, ∑ a : Path P (clock (beforeCCZ := beforeCCZ) j node) Rounds,
        ∑ q : Mask (V lam C), ∑ s : Syn (V lam C) × Syn (V lam C), ∑ d : OriginalDecoderPauliTape (V lam C), ∑ y,
          (OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d y).re := by
  unfold OriginalForestActualFamily.highRead
  simp only [Finset.sum_apply,Complex.re_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Qubits (compiledTargetCircuit lam C).outW.length)))]
  rw [Finset.sum_comm]

end

end QSampVerif.HNTest.NativeMeasurement
