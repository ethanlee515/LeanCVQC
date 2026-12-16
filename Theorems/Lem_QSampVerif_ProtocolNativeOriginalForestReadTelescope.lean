import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadFold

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

def originalForestActualStoppedOn (member : Roots R → CCZPublicMembers (D lam C)) (j : Roots R) (node : CCZTreeNode (D lam C))
    (A : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      member (rank R j node)))
    (common : Transcript) (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) (leaf : Leaf R) :
    Qubits (compiledTargetCircuit lam C).outW.length → ℂ :=
  match A with
  | none => 0
  | some B => OriginalForestActualFamily.highRead spec member j node B (R.rootAt j).layout common G clear fresh retired blank leaf

/-- A genuine stopped read carries exactly the first-high mass at the
specified visible and strict clear prefix. -/
def originalForestActualStopped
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
  if hk : k < R.nodes then
    let st := start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
    let addr := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    let hr : rank R addr.1 addr.2 = k := congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,hk⟩)
    let AType (n : ℕ) := Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member n
    let A := (originalForestActualPrefix spec splitState leaf initial k p).map (cast (congrArg AType hr.symm))
    originalForestActualStoppedOn spec state.member addr.1 addr.2 A state.prior state.operator clear fresh state.retired blank leaf
  else 0

theorem originalForestActualStopped_at
    (leaf : Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) (base : H → Clear R) (fallback : RegisterBasis (V lam C) 3 → ℂ)
    (j : Roots R) (node : CCZTreeNode (D lam C))
    (p : Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P (rank R j node))
    (h : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H (rank R j node) p) :
    let k := rank R j node
    let st := start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
    originalForestActualStopped spec leaf splitState initial fresh blank H base fallback k p h =
      originalForestActualStoppedOn spec state.member j node (originalForestActualPrefix spec splitState leaf initial k p)
        state.prior state.operator clear fresh state.retired blank leaf := by
  intro k st g r cap state clear
  have hk : k < R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  unfold originalForestActualStopped
  rw [dif_pos hk]
  dsimp only
  let A := originalForestActualPrefix spec splitState leaf initial k p
  have hAux (addr : Roots R × CCZTreeNode (D lam C))
      (hr : rank R addr.1 addr.2 = k) (ha : addr = (j,node)) :
      originalForestActualStoppedOn spec state.member addr.1 addr.2 (A.map (cast (congrArg
        (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
          (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) state.member)
        hr.symm))) state.prior state.operator clear fresh state.retired blank leaf =
      originalForestActualStoppedOn spec state.member j node A state.prior state.operator clear fresh state.retired blank leaf := by
    subst addr
    cases A <;> rfl
  exact hAux _ (congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,hk⟩))
    (R.literalForestNodeEquiv.symm_apply_apply (j,node))

/-- Telescope the genuine original forest read through every actual
visible and strict clear refinement. The stopped terms use the
original selected native readers and the final term retains the
actual uniformly keyed target boundary. -/
theorem originalForestActualRead_decompose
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
    (hRet : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (splitState.member i) (R.originalCCZTreePrefix 0 i) (splitState.retired i))
    (initialWeight : H → ℝ) (o : Qubits (compiledTargetCircuit lam C).outW.length) :
    let st := start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let VCell (k : ℕ) := OriginalCCZVisibleCell (V lam C) P st k
    let Prefix := OriginalCCZVisiblePrefix VCell
    let Hidden (k : ℕ) (p : Prefix k) := NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H k p
    let weight (k : ℕ) (p : Prefix k) (z : Hidden k p) :=
      if R.originalCCZForestHiddenCompatible split tracks st g r cap leaf splitState H (originalForestPrivateOrder (R := R)) k p z
      then R.originalCCZForestHiddenWeight split tracks st g r cap leaf splitState H base initialWeight fallback k p z else 0
    let read := originalForestActualRead spec leaf splitState initial fresh blank H base fallback
    let stopped := originalForestActualStopped spec leaf splitState initial fresh blank H base fallback
    (∑ h : H, initialWeight h * (read 0 () h o).re) =
      (∑ k ∈ Finset.range R.nodes, ∑ p : Prefix k, ∑ z : Hidden k p, weight k p z * (stopped k p z o).re) +
      ∑ p : Prefix R.nodes, ∑ z : Hidden R.nodes p, weight R.nodes p z * (read R.nodes p z o).re := by
  intro st g r cap VCell Prefix Hidden weight read stopped
  let refineAt (k : ℕ) (p : Prefix k) (a : VCell k) (_ : Unit) :=
    R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
      (originalForestPrivateOrder (R := R)) k p a
  let calcRead (k : ℕ) (p : Prefix k) (_ : Unit) (z : Hidden k p) (o : Qubits (compiledTargetCircuit lam C).outW.length) :=
    (read k p z o).re
  let calcHigh (k : ℕ) (p : Prefix k) (_ : Unit) (z : Hidden k p) (o : Qubits (compiledTargetCircuit lam C).outW.length) :=
    (stopped k p z o).re
  have hStep (k : ℕ) (hk : k < R.nodes) (p : Prefix k) (h : Hidden k p)
      (o : Qubits (compiledTargetCircuit lam C).outW.length) :
      calcRead k p () h o = calcHigh k p () h o + ∑ a : VCell k, ∑ b : Hidden (k+1) (p,a),
        refineAt k p a () h b * calcRead (k+1) (p,a) () b o := by
    obtain ⟨⟨j,node⟩,he⟩ := R.literalForestNodeEquiv.surjective ⟨k,hk⟩
    have hr : rank R j node = k := congrArg Fin.val he
    subst k
    let k := rank R j node
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    change (read k p h o).re = (stopped k p h o).re + ∑ a : VCell k, ∑ b : Hidden (k+1) (p,a),
      refineAt k p a () h b * (read (k+1) (p,a) b o).re
    have hStop := originalForestActualStopped_at spec leaf splitState initial fresh blank H base fallback j node p h
    dsimp only at hStop
    cases ha : originalForestActualPrefix spec splitState leaf initial k p with
    | none =>
      have hz (a : VCell k) := originalForestActualPrefix_none_succ spec splitState leaf initial k p a ha
      have h0 : read k p h = 0 := by
        simp only [read,originalForestActualRead,ha,originalForestActualReadOn]
      have h1 (a : VCell k) (b : Hidden (k+1) (p,a)) : read (k+1) (p,a) b = 0 := by
        simp only [read,originalForestActualRead,hz a,originalForestActualReadOn]
      have hS : stopped k p h = 0 := by
        unfold stopped
        rw [hStop,ha]
        rfl
      simp only [h0,hS,h1,Pi.zero_apply,Complex.zero_re,mul_zero,Finset.sum_const_zero,add_zero]
    | some A =>
      let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
      have hS : stopped k p h = OriginalForestActualFamily.highRead spec state.member j node A (R.rootAt j).layout
          state.prior state.operator clear fresh state.retired blank leaf := by
        unfold stopped
        rw [hStop,ha]
        rfl
      have ret := R.originalCCZForestVisibleState_retired split tracks st g r cap leaf splitState hRet k hk.le p
      have run := originalForestActualRead_named_step spec j node leaf splitState initial hStart hClock
        fresh blank H base fallback hBase hFallback hFresh hBlank p h ret A ha
      have eqRead := congrArg (fun f : Qubits (compiledTargetCircuit lam C).outW.length → ℂ => (f o).re) run
      simpa only [calcHigh,calcRead,refineAt,read,hS,Pi.add_apply,Complex.add_re,Finset.sum_apply,Complex.re_sum,
        Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul] using eqRead
  have hFold := originalCCZDependentReadout_decompose (fun _ : Unit => initialWeight) refineAt calcRead calcHigh R.nodes () hStep o
  dsimp only at hFold
  have hWeight (k : ℕ) (p : Prefix k) (z : Hidden k p) :
      originalCCZDependentWeight (fun _ : Unit => initialWeight) refineAt k p () z = weight k p z :=
    R.originalCCZForestHiddenGuardedWeight_eq split tracks st g r cap leaf splitState H base initialWeight fallback
      (originalForestPrivateOrder (R := R)) k p z
  simp only [calcRead,calcHigh,hWeight] at hFold
  exact hFold

end

end QSampVerif.HNTest.NativeMeasurement
