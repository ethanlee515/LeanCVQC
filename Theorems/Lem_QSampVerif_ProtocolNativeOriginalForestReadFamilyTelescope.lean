import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadTelescope
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestWeightEnvelope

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
open scoped Classical Matrix ComplexOrder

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

private theorem hiddenWeight_factor {v depth ambient st gates reports cap : ℕ} {P : Prover}
    (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (leaf : Roots R → Fin (14^depth) → Bool) (initial : R.OriginalCCZForestVisibleState P)
    (H : Type) (base : H → Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (weight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ) (k : ℕ)
    (p : OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P st) k)
    (z : R.OriginalCCZForestHiddenPrefix split tracks st gates reports cap leaf initial R.π H k p) :
    R.originalCCZForestHiddenWeight split tracks st gates reports cap leaf initial H base weight fallback k p z =
      weight (R.originalCCZForestHiddenInitial split tracks st gates reports cap leaf initial H k p z) *
        R.originalCCZForestHiddenWeight split tracks st gates reports cap leaf initial H base (fun _ => 1) fallback k p z := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    simp only [NativeCCZRun.originalCCZForestHiddenWeight,NativeCCZRun.originalCCZForestHiddenInitial,mul_one]
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · simp only [NativeCCZRun.originalCCZForestHiddenWeight,NativeCCZRun.originalCCZForestHiddenInitial,dif_pos hk,ih p z.1,mul_assoc]
    · simp only [NativeCCZRun.originalCCZForestHiddenWeight,dif_neg hk,mul_zero]

private theorem sum_source_product {H I : Type*} [Fintype H] [Fintype I]
    (src : I → H) (weight : I → ℝ) (read : H → I → ℝ) :
    (∑ b : H, ∑ a : I, (if src a = b then weight a else 0) * read b a) = ∑ a : I, weight a * read (src a) a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem (src a) (Finset.mem_univ _) (fun b _ h => by rw [if_neg (Ne.symm h),zero_mul]),if_pos rfl]

private theorem sum_type_comm {H I : Type*} [Fintype H] [Fintype I] (f : H → I → ℝ) :
    (∑ h : H, ∑ i : I, f h i) = ∑ i : I, ∑ h : H, f h i := Finset.sum_comm

private theorem sum_range_comm {H : Type*} [Fintype H] (n : ℕ) (f : H → ℕ → ℝ) :
    (∑ h : H, ∑ i ∈ Finset.range n, f h i) = ∑ i ∈ Finset.range n, ∑ h : H, f h i := Finset.sum_comm

/-- The actual pad-family read is real and nonnegative on every pure
original input and vanishes at missing boundaries. -/
theorem originalForestActualReadOn_positive
    (k : ℕ) (members : Roots R → CCZPublicMembers (D lam C))
    (family : Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) members k))
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (o : Qubits (compiledTargetCircuit lam C).outW.length) :
    let out := originalForestActualReadOn k members family G clear fresh retired blank o
    0 ≤ out.re ∧ out = (out.re : ℂ) := by
  intro out
  cases family with
  | none => exact ⟨le_rfl,rfl⟩
  | some A =>
    let Tape := R.originalCCZForestSlots lam C k members → Pad (Positions (V lam C))
    letI : Fintype Tape := Fintype.ofFinite _
    let clock := start beforeCCZ lam C+k*Rounds
    let remain := prior.rounds (commonInput lam C)-clock+(targetReadRounds lam C).length
    let input (t : Tape) := G *ᵥ R.originalCCZForestPureKet (A.family.witness t).layout A.family.originalJobs k members
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear (occupiedPadValue t) orders fresh retired blank
    let reads (t : Tape) := nativeAcceptedOutputLinear P (A.family.witness t).next (protocolOriginalForestTargetOutput (A.family.witness t))
      clock remain (A.family.witness t).prior (amplitudeDensity (input t))
    let row (t : Tape) := reads t o
    have hRow (t : Tape) : 0 ≤ (row t).re ∧ row t = ((row t).re : ℂ) :=
      (nativeAcceptedOutputLinear_positive P (A.family.witness t).next (protocolOriginalForestTargetOutput (A.family.witness t))
        clock remain (A.family.witness t).prior (amplitudeDensity (input t)) (Matrix.posSemidef_vecMulVec_self_star _)).1 o
    have hOut : out = (Fintype.card Tape : ℂ)⁻¹ * ∑ t, row t := by
      change ((Fintype.card Tape : ℂ)⁻¹ • ∑ t : Tape, reads t) o = _
      simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,row]
    have hSum : (∑ t : Tape, row t) = ((∑ t : Tape, (row t).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun t _ => (hRow t).2
    rw [hOut,hSum,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re]
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => (hRow t).1),rfl⟩

/-- The exact fixed-tape telescope with a different genuine original
post-decoration family at each startup hidden sample. Each later
strict history reads exactly the family of its own startup label. -/
theorem originalForestActualRead_decompose_family
    (leaf : Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (H : Type) [Fintype H]
    (initial : H → Option (Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (hStart : splitState.prior.length = start beforeCCZ lam C)
    (hClock : start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (base : H → Clear R) (fallback : RegisterBasis (V lam C) 3 → ℂ)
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
    let Hidden (k : ℕ) (p : Prefix k) := R.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H k p
    let source (k : ℕ) (p : Prefix k) := R.originalCCZForestHiddenInitial split tracks st g r cap leaf splitState H k p
    let weight (k : ℕ) (p : Prefix k) (z : Hidden k p) :=
      if R.originalCCZForestHiddenCompatible split tracks st g r cap leaf splitState H (originalForestPrivateOrder (R := R)) k p z
      then R.originalCCZForestHiddenWeight split tracks st g r cap leaf splitState H base initialWeight fallback k p z else 0
    let read (b : H) := originalForestActualRead spec leaf splitState (initial b) fresh blank H base fallback
    let stopped (b : H) := originalForestActualStopped spec leaf splitState (initial b) fresh blank H base fallback
    (∑ h : H, initialWeight h * (read h 0 () h o).re) =
      (∑ k ∈ Finset.range R.nodes, ∑ p : Prefix k, ∑ z : Hidden k p,
        weight k p z * (stopped (source k p z) k p z o).re) +
      ∑ p : Prefix R.nodes, ∑ z : Hidden R.nodes p, weight R.nodes p z * (read (source R.nodes p z) R.nodes p z o).re := by
  intro st g r cap VCell Prefix Hidden source weight read stopped
  let initialAt (b h : H) := if h = b then initialWeight h else 0
  let eligible (k : ℕ) (p : Prefix k) (z : Hidden k p) :=
    R.originalCCZForestHiddenCompatible split tracks st g r cap leaf splitState H (originalForestPrivateOrder (R := R)) k p z
  let weightAt (b : H) (k : ℕ) (p : Prefix k) (z : Hidden k p) :=
    if eligible k p z then
      R.originalCCZForestHiddenWeight split tracks st g r cap leaf splitState H base (initialAt b) fallback k p z else 0
  have hWeight (b : H) (k : ℕ) (p : Prefix k) (z : Hidden k p) :
      weightAt b k p z = if source k p z = b then weight k p z else 0 := by
    have hb := hiddenWeight_factor R split tracks leaf splitState H base (initialAt b) fallback k p z
    have ha := hiddenWeight_factor R split tracks leaf splitState H base initialWeight fallback k p z
    change _ = initialAt b (source k p z) * _ at hb
    change _ = initialWeight (source k p z) * _ at ha
    by_cases hs : source k p z = b
    · have hInitial : initialAt b (source k p z) = initialWeight (source k p z) := if_pos hs
      simp only [weightAt,weight,eligible,if_pos hs,hb,ha,hInitial]
    · have hInitial : initialAt b (source k p z) = 0 := if_neg hs
      simp only [weightAt,if_neg hs,hb,hInitial,zero_mul,ite_self]
  have hFold (b : H) := originalForestActualRead_decompose spec leaf splitState (initial b) hStart hClock fresh blank H base fallback
    hBase hFallback hFresh hBlank hRet (initialAt b) o
  have hStartSum : (∑ b, ∑ h, initialAt b h * (read b 0 () h o).re) =
      ∑ h, initialWeight h * (read h 0 () h o).re :=
    sum_source_product id initialWeight (fun b h => (read b 0 () h o).re)
  have hStops : (∑ b, ∑ k ∈ Finset.range R.nodes, ∑ p : Prefix k, ∑ z : Hidden k p,
      weightAt b k p z * (stopped b k p z o).re) =
      ∑ k ∈ Finset.range R.nodes, ∑ p : Prefix k, ∑ z : Hidden k p,
        weight k p z * (stopped (source k p z) k p z o).re := by
    refine (sum_range_comm R.nodes (fun b k => ∑ p : Prefix k, ∑ z : Hidden k p,
      weightAt b k p z * (stopped b k p z o).re)).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (sum_type_comm (fun b (p : Prefix k) => ∑ z : Hidden k p, weightAt b k p z * (stopped b k p z o).re)).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hWeight]
    exact sum_source_product (source k p) (weight k p) (fun b z => (stopped b k p z o).re)
  have hTerminal : (∑ b, ∑ p : Prefix R.nodes, ∑ z : Hidden R.nodes p, weightAt b R.nodes p z * (read b R.nodes p z o).re) =
      ∑ p : Prefix R.nodes, ∑ z : Hidden R.nodes p, weight R.nodes p z * (read (source R.nodes p z) R.nodes p z o).re := by
    refine (sum_type_comm (fun b (p : Prefix R.nodes) => ∑ z : Hidden R.nodes p,
      weightAt b R.nodes p z * (read b R.nodes p z o).re)).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hWeight]
    exact sum_source_product (source R.nodes p) (weight R.nodes p) (fun b z => (read b R.nodes p z o).re)
  refine hStartSum.symm.trans ((Finset.sum_congr rfl fun b _ => hFold b).trans ?_)
  exact Finset.sum_add_distrib.trans (congrArg₂ (· + ·) hStops hTerminal)

end

end QSampVerif.HNTest.NativeMeasurement
