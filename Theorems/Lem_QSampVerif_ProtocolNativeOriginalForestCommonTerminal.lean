import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonTerminalKey

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Pick
private abbrev Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev Prefix (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (V lam C) P (start beforeCCZ lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

variable (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (slots : Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (fallback : RegisterBasis (V lam C) 3 → ℂ)
variable (H : Code (V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear R) (weight : ∀ π, H π → ℝ)

variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other place slots initial H)

variable (p : Prefix beforeCCZ lam C P R.nodes)

open OriginalForestTerminalData

variable (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C) (hRoster : B.roster = R.roster)

private theorem option_eq_none_of_not_present {α : Type*} (a : Option α) (ha : ¬ a.isSome = true) : a = none := by
  cases a <;> simp_all

private theorem option_read_eq {α : Type*} (read : Option α → ℂ) (value : ℂ) (a : Option α)
    (hNone : read none = 0) (hSome : ∀ x, read (some x) = value) :
    read a = @ite ℂ (a.isSome = true) (Classical.propDecidable _) value 0 := by
  cases a with
  | none => simpa only [Option.isSome_none, Bool.false_eq_true, if_false] using hNone
  | some x => simpa only [Option.isSome_some, if_true] using hSome x

/-- Every original terminal visible history has its literal target law
plus a first-high remainder bounded by its carried physical reference. -/
theorem originalForestCoupledTerminal_decompose
    (seed0 : NativeCCZKeyState (V lam C)) (hPlace : place = B.place)
    (hFresh : fresh = targetOriginalFreshPacketPlacement B R hJobs hRoster spec.depth seed0)
    (hClock : st (beforeCCZ := beforeCCZ) (lam := lam) (C := C) + R.horizon = prior.rounds (commonInput lam C))
    (hTarget : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C) + (targetReadRounds lam C).length)
    (hCount : 0 < (targetReadRounds lam C).length)
    (hStart : initial.prior.length = st (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
    (hBase : ∀ π h, (template R π).OriginalCCZForestClearInvariant leaf 0 (base π h))
    (hFallback : nativePlainMass fallback = 1)
    (hWeight : ∀ π, (∀ a, 0 ≤ weight π a) ∧ (∑ a, weight π a) ≤ 1)
    (hLow : ∀ j, (Finset.univ.filter (fun l => leaf j l = true)).card < 2^D lam C)
    (aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C)))) :
    let state := terminalState (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial p
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster spec.depth seed0
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes state.member)
    let ref := R.originalCCZForestVisibleBudget P geom R.nodes state blank
    (∀ j, (R.rootAt j).layout.TreeResidueSupported (state.member j) (R.originalCCZTreePrefix R.nodes j) (state.retired j)) →
    SupportedAwayFrom (Set.range final) blank →
    ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Output lam C → ℝ,
      (∀ o, 0 ≤ high o ∧ originalForestCoupledTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family p o =
        q * (compiledTargetCircuit lam C).outputDist o + high o) ∧
      (∑ o, high o) ≤ if R.nodes = 0 ∨ st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)+R.nodes*cczDistillationNodeRounds ≤ P.steps.length then
        ((Fintype.card Pick : ℝ)⁻¹)^R.nodes * ((2/3 : ℝ)^(3^V lam C) * ref) else 0 := by
  intro state geom final ref hRet hBlank
  let st := st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)
  let cap := cap (Vfy := Vfy) (lam := lam) (C := C)
  let g := gates (lam := lam) (C := C)
  let r := reports (lam := lam) (C := C)
  let Target := Target lam C
  let K := Code (V lam C)
  let HH := OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p
  letI (π : K) : Fintype (HH π) := inferInstanceAs (Fintype
    (OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π))
  let recover := originalForestTerminalRecover (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p
  let clear := terminalClear (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial fallback H base p
  let mass := terminalWeight (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial fallback H base weight p
  let terminal π a s z := onTerminal (beforeCCZ := beforeCCZ) R hJobs hLength other place slots spec leaf initial H family p π a s z
  let readPart (π : K) (a : Control R) (s : Target) (z : HH π)
      (part : Option (OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
        (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
        (originalForestCoupledRun R hJobs hLength other π a s) place (fun i j => s (i,j)) slots state.member R.nodes)) :=
    originalForestActualReadOn (P := P) (R := originalForestCoupledRun R hJobs hLength other π a s)
      R.nodes state.member part state.operator (clear π z) fresh state.retired blank
  let read π a s z := readPart π a s z (terminal π a s z)
  let Y y := originalForestCoupledTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family p y
  have hMean (y : Output lam C) : Y y =
      (Fintype.card Target : ℝ)⁻¹ * ∑ s : Target, (Fintype.card K : ℝ)⁻¹ * ∑ π : K,
        (Fintype.card (Control R) : ℝ)⁻¹ * ∑ a : Control R, ∑ z : HH π,
          if a = recover π z then mass π z * (read π a s z y).re else 0 := by
    change (Fintype.card Target : ℝ)⁻¹ * (∑ s : Target, (Fintype.card K : ℝ)⁻¹ * ∑ π : K,
      (Fintype.card (Control R) : ℝ)⁻¹ * ∑ a : Control R,
        originalForestCoupledKeyTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s p y) = _
    refine congrArg ((Fintype.card Target : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ => ?_)
    refine congrArg ((Fintype.card K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun π _ => ?_)
    refine congrArg ((Fintype.card (Control R) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ => ?_)
    exact originalForestCoupledKeyTerminal_on_common R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family p π a s y
  by_cases hLengthOK : R.nodes = 0 ∨ st+R.nodes*cczDistillationNodeRounds ≤ P.steps.length
  · by_cases hex : ∃ (π : K) (a : Control R) (s : Target) (z : HH π), (terminal π a s z).isSome = true
    · let π0 : K := hex.choose
      let a0 : Control R := hex.choose_spec.choose
      let s0 : Target := hex.choose_spec.choose_spec.choose
      let z0 : HH π0 := hex.choose_spec.choose_spec.choose_spec.choose
      have he : (terminal π0 a0 s0 z0).isSome = true := hex.choose_spec.choose_spec.choose_spec.choose_spec
      let A0 := (terminal π0 a0 s0 z0).get he
      let T0 := originalForestCoupledRun R hJobs hLength other π0 a0 s0
      let M : OriginalCCZPhysicalBoundaryFamily (R.withSecrets π0 T0.orders T0.orderLength) state.member R.nodes
          Vfy (commonInput lam C) st g r split tracks lam C := A0.family
      let L : OriginalCCZPhysicalBoundaryFamily R state.member R.nodes Vfy (commonInput lam C) st g r split tracks lam C :=
        ⟨M.originalJobs,M.witness,M.fresh,M.selected,M.pad⟩
      let p0 : R.originalCCZForestSlots lam C R.nodes state.member → Pad (Positions (V lam C)) := fun _ => ⟨0,0⟩
      let seed := (L.witness p0).seed
      let chart := B.selectedPhysicalInput R hJobs spec.depth seed
      let χ : QState (Pprep lam C).n := fun x => (∏ j, state.retired j x) * blank x
      let G := state.operator * targetOriginalInitialPlacement chart spec.outputNodup split tracks (targetOriginalAmbientExterior chart χ)
      let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
      have hPlace0 : (L.witness p0).layout.place = place := (A0.data (fun _ => ⟨0,0⟩)).place_eq
      have hWitness : (L.witness p0).layout.selectedPhysicalInput (L.witness p0).run (L.witness p0).jobs spec.depth (L.witness p0).seed = chart :=
        terminalSelectedPhysicalInput_eq_original R state.member L p0 B hRoster spec.depth (hPlace0.trans hPlace)
      have hMember (j : Roots R) : state.member j (cczTreeRoot spec.depth) =
          cczStateMembers (j.val*cczDistillationNodes (D lam C)) seed.verifierState (cczTreeRoot spec.depth) :=
        congrFun (terminalState_member R state.member L p0 j) (cczTreeRoot spec.depth)
      have hGeom : geom = R.targetOriginalCCZForestPlace B hJobs hRoster spec.depth seed :=
        R.targetOriginalCCZForestPlace_eq_of_state B hJobs hRoster spec.depth seed0 seed
      have hFresh' (x : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C)) : fresh x = chart.originalFreshWire x :=
        (congrArg (fun e => e x) hFresh).trans (congrArg (fun e => e (Sum.inr x.1,x.2)) hGeom)
      have hRange : Set.range final = chart.initialWires := by
        change Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes state.member)) = _
        rw [hGeom]
        exact R.targetOriginalCCZForestTerminal_range B hJobs hRoster spec.depth seed state.member hMember
      have hBlank' : SupportedAwayFrom chart.initialWires blank := by simpa only [hRange] using hBlank
      have hRet' (j : Roots R) : (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (state.member j)
          (R.originalCCZTreePrefix R.nodes j) (state.retired j) := by
        have h := (R.originalCCZReplayBlock B hJobs j).place_eq_of_roster (R.rootAt j).layout
          ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt j).jobsEq)).trans (hRoster.trans (R.rootAt j).rosterEq.symm))
        simpa only [TreeResidueSupported,RetiredAgree,h] using hRet j
      have hMass : refMass (nativePacketUniformReference
          (targetChronologicalBasis (V lam C) lam C Unit spec.outputNodup split tracks 0)) G = ref := by
        have hb := protocolNativeOriginalForest_visibleTargetReference P R B hJobs hRoster spec.depth seed state blank
          spec.outputNodup split tracks hMember hRet'
          (show SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn
            (R.targetOriginalCCZForestPlace B hJobs hRoster spec.depth seed)
            (R.originalCCZForestSlots lam C R.nodes state.member))) blank from by
              rw [← hGeom]; exact hBlank)
        exact hb.trans (congrArg (fun m => R.originalCCZForestVisibleBudget P m R.nodes state blank) hGeom.symm)
      have hCommon : state.prior.length = prior.rounds (commonInput lam C) :=
        (R.originalCCZForestVisibleState_prior_length split tracks st g r cap leaf initial hStart R.nodes le_rfl p).trans hClock
      let adm (a : Control R) (s : Target) (π : K) (z : HH π) := (terminal π a s z).isSome = true
      let actual (a : Control R) (s : Target) (π : K) (z : HH π) (o : Qubits C.outW.length) := read π a s z (route o)
      have hActual (a : Control R) (s : Target) (π : K) (z : HH π) (o : Qubits C.outW.length) :
          actual a s π z o = @ite ℂ (adm a s π z) (Classical.propDecidable _)
            ((Fintype.card (TargetPhysicalPadInput (V lam C) lam C) : ℂ)⁻¹ * ∑ t : TargetPhysicalPadInput (V lam C) lam C,
              originalForestPublicTargetRead P spec.outputNodup chart G (prior.rounds (commonInput lam C)) cap state.prior (π,s,t) 1 o) 0 := by
        let T := originalForestCoupledRun R hJobs hLength other π a s
        let part := terminal π a s z
        change readPart π a s z part (route o) = @ite ℂ (part.isSome = true) (Classical.propDecidable _) _ 0
        refine option_read_eq (fun part => readPart π a s z part (route o)) _ part rfl ?_
        intro A
        let state' := state.rebase (T := T) rfl
        have hClear := (template R π).originalCCZForestHiddenClear_invariant split tracks st g r cap leaf (templateStart R initial π)
          (H π) (base π) (hBase π) fallback hFallback R.nodes le_rfl p z
        have hChart (t : R.originalCCZForestSlots lam C R.nodes state.member → Pad (Positions (V lam C))) :
            (A.family.witness t).layout.selectedPhysicalInput (A.family.witness t).run (A.family.witness t).jobs spec.depth
              (A.family.witness t).seed = chart :=
          (selectedPhysicalInput_eq_of_terminal_withSecrets R state.member π T.orders T.orderLength L A.family spec.depth p0 t
            (hPlace0.trans (A.data t).place_eq.symm)).symm.trans hWitness
        exact protocolNativeOriginalForest_terminalActualCommon P T spec place (fun i j => s (i,j)) slots state' leaf (clear π z) A chart fresh blank
          hTarget hCommon hLow hClear hRet (fun _ => hChart _) hFresh' hBlank' o
      have hEnvelope (π : K) : (∀ z : HH π, 0 ≤ mass π z) ∧ ∑ z : HH π, mass π z ≤ 1 :=
        (template R π).originalCCZForestHiddenWeight_subprobability split tracks st g r cap leaf (templateStart R initial π)
          (H π) (base π) (hBase π) (weight π) (hWeight π) fallback hFallback R.nodes le_rfl p
      have hDecompose := originalForestTerminalHiddenMean_decompose P spec.outputNodup chart G
        (prior.rounds (commonInput lam C)) cap state.prior aux hCount R.nodes HH recover mass (fun π => (hEnvelope π).2)
        (fun _ _ => mass) (fun _ _ π z => ⟨(hEnvelope π).1 z,le_rfl⟩) adm actual hActual
      let q := hDecompose.choose
      have hq := hDecompose.choose_spec.1
      let error := hDecompose.choose_spec.2.choose
      have hRead := hDecompose.choose_spec.2.choose_spec.1
      have hError := hDecompose.choose_spec.2.choose_spec.2
      refine ⟨q,hq,error ∘ route.symm,?_,?_⟩
      · intro y
        let o := route.symm y
        have hRoute : route o = y := route.apply_symm_apply y
        let row (s : Target) := ∑ π : K, (Fintype.card (Control R) : ℝ)⁻¹ * ∑ a : Control R, ∑ z : HH π,
          if a = recover π z then mass π z * (actual a s π z o).re else 0
        have hMerge : (∑ s : Target, (Fintype.card K : ℝ)⁻¹ * row s) = (Fintype.card K : ℝ)⁻¹ * ∑ s : Target, row s :=
          (Finset.mul_sum _ _ _).symm
        have hAvg := (hMean (route o)).trans (congrArg ((Fintype.card Target : ℝ)⁻¹ * ·) hMerge)
        have hy := hAvg.trans (hRead o).2
        have hLaw := hy.trans (congrArg (fun t => q*t+error o) (compiledTarget_outputDist_atWord lam C o).symm)
        refine ⟨(hRead o).1,(congrArg Y hRoute.symm).trans ?_⟩
        exact hLaw.trans (congrArg (fun t => q * (compiledTargetCircuit lam C).outputDist t + error o) hRoute)
      · have hSum : (∑ y : Output lam C, (error ∘ route.symm) y) = ∑ o : Qubits C.outW.length, error o :=
          (route.sum_comp (error ∘ route.symm)).symm.trans
            (Finset.sum_congr rfl fun o _ => congrArg error (route.symm_apply_apply o))
        let c : ℝ := ((Fintype.card Pick : ℝ)⁻¹)^R.nodes
        let δ : ℝ := (2/3 : ℝ)^(3^V lam C)
        have hScale : δ * (c * refMass (nativePacketUniformReference
            (targetChronologicalBasis (V lam C) lam C Unit spec.outputNodup split tracks 0)) G) = c * (δ * ref) :=
          (congrArg (fun m => δ * (c * m)) hMass).trans (mul_left_comm δ c ref)
        exact hSum.trans_le (hError.trans_eq (hScale.trans (if_pos hLengthOK).symm))
    · have hZero (π : K) (a : Control R) (s : Target) (z : HH π) : terminal π a s z = none :=
        option_eq_none_of_not_present _ (fun ht => hex ⟨π,a,s,z,ht⟩)
      have hr (y : Output lam C) (π : K) (a : Control R) (s : Target) (z : HH π) : read π a s z y = 0 := by
        exact congrArg (fun part => readPart π a s z part y) (hZero π a s z)
      refine ⟨0,le_rfl,fun _ => 0,fun y => ⟨le_rfl,?_⟩,?_⟩
      · change Y y = 0 * (compiledTargetCircuit lam C).outputDist y + 0
        simp only [hMean,hr,Complex.zero_re,mul_zero,ite_self,Finset.sum_const_zero,zero_mul,add_zero]
      · simp only [Finset.sum_const_zero]
        have hr : 0 ≤ ((Fintype.card Pick : ℝ)⁻¹)^R.nodes * ((2/3 : ℝ)^(3^V lam C) * ref) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) (R.originalCCZForestVisibleBudget_nonneg geom blank R.nodes state))
        exact hr.trans_eq (if_pos hLengthOK).symm
  · have hz (π : K) (z : HH π) : mass π z = 0 :=
      (template R π).originalCCZForestHiddenWeight_eq_zero_of_unavailable split tracks st g r cap leaf (templateStart R initial π)
        (H π) (base π) (weight π) fallback R.nodes p z hLengthOK
    refine ⟨0,le_rfl,fun _ => 0,fun y => ⟨le_rfl,?_⟩,?_⟩
    · change Y y = 0 * (compiledTargetCircuit lam C).outputDist y + 0
      simp only [hMean,hz,zero_mul,ite_self,Finset.sum_const_zero,mul_zero,add_zero]
    · simp only [Finset.sum_const_zero]
      exact (show (0 : ℝ) ≤ 0 from le_rfl).trans_eq (if_neg hLengthOK).symm

end

end QSampVerif.HNTest.NativeMeasurement
