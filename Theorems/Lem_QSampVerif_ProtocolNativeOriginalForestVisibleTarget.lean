import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestOrderWeightedTarget
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleBudget
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZToTargetReadout
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetObserver

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection FourRosterReplay CCZGlobalPreparationLayout
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

/-- The accepted native reader at a completed physical forest is the
literal target suffix on that witness's actual tape and transcript. -/
theorem protocolNativeOriginalForest_terminalRead_eq
    {lam past : ℕ} {C : TargetCircuit} {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (P : Prover)
    (W : OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
      (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks)
    (hLast : past = W.run.nodes) :
    let x := commonInput lam C
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let clock := beforeCCZ.rounds x+past*cczDistillationNodeRounds
    beforeCCZ.rounds x+W.run.horizon = start → Vfy.rounds x = start+count →
    nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) clock (start-clock+count) W.prior =
      protocolNativeRetainedFourOutput Vfy lam C P start W.tape W.prior := by
  intro x start count clock hClock hTarget
  have hCut : clock = start := (congrArg (fun n => beforeCCZ.rounds x+n*cczDistillationNodeRounds) hLast).trans hClock
  have hLen : Vfy.rounds x-start = count := by rw [hTarget,Nat.add_sub_cancel_left]
  let width := (compiledTargetCircuit lam C).outW.length
  let answer (tr : Transcript) := Vfy.output (Vfy.view x W.tape tr)
  let decode (tr : Transcript) := (answer tr).bind (fun s => nativeOutputWord width (some s))
  have hDecode : protocolOriginalForestTargetOutput W = decode := by
    funext tr
    change nativeOutputWord width (answer tr) = decode tr
    cases h : answer tr <;> simp [decode,h,nativeOutputWord]
  change nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) clock (start-clock+count) W.prior =
    nativeAcceptedOutputLinear P W.next decode start (Vfy.rounds x-start) W.prior
  rw [hCut,Nat.sub_self,zero_add,hDecode,hLen]

/-- With the genuine completed original member chart, the carried
visible forest reference is the original normalized target reference. -/
theorem protocolNativeOriginalForest_visibleTargetReference
    {ambient lam : ℕ} {C : TargetCircuit} (P : Prover)
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C)
    (s : NativeCCZKeyState (V lam C)) (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient)
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hMember : ∀ j, state.member j (cczTreeRoot hDepth) =
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState (cczTreeRoot hDepth)) :
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes state.member)
    let exterior := targetOriginalAmbientExterior chart (fun x => (∏ j, state.retired j x) * blank x)
    let Ω := nativePacketUniformReference (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0)
    (∀ j, (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (state.member j)
      (R.originalCCZTreePrefix R.nodes j) (state.retired j)) →
    SupportedAwayFrom (Set.range final) blank →
    refMass Ω (state.operator * targetOriginalInitialPlacement chart hOut split tracks exterior) =
      R.originalCCZForestVisibleBudget P geom R.nodes state blank := by
  intro chart geom final exterior Ω hRetired hBlank
  let ξ := R.originalCCZForestExterior final state.retired blank
  have hMass := R.targetOriginalCCZForestTerminal_mass B hJobs hRoster hDepth s state.member hOut split tracks
    hMember state.operator ξ
  have hExterior := R.originalCCZForestExterior_target_column B hJobs hRoster hDepth s state.member state.retired blank
    hRetired hMember hBlank
  dsimp only at hMass hExterior
  rw [hExterior] at hMass
  exact hMass

/-- A fixed visible original terminal row uses the same reference in
Section 10 and at the target. Its actual target reader is zero when a
required literal reply width is unavailable. -/
def ProtocolNativeOriginalForestVisibleTargetSpec
    {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {lam : ℕ} {C : TargetCircuit}
    (prior : ClassicalVerifier) (bank retained offset : Str → Str)
    (P : Prover) (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C)
    (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C)
    (s : NativeCCZKeyState (V lam C)) (state : R.OriginalCCZForestVisibleState P) (blank : QState (Pprep lam C).n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (slots : Slots lam C)
    (w : Orders lam C → Equiv.Perm (Positions (V lam C)) → ℝ) : Prop :=
  let x := commonInput lam C
  let start := prior.rounds x
  let count := (targetReadRounds lam C).length
  let v := V lam C
  let chart := B.selectedPhysicalInput R hJobs hDepth s
  let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
  let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes state.member)
  let χ : QState (Pprep lam C).n := fun x => (∏ j, state.retired j x) * blank x
  let budget := R.originalCCZForestVisibleBudget P geom R.nodes state blank
  let S := TargetPhysicalSecrets v lam C
  let E := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth state.member
  let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
  Vfy.rounds x = start+count → state.prior.length = start → 0 < count → offset x = unary (offset x).length →
  (∀ j, (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (state.member j)
    (R.originalCCZTreePrefix R.nodes j) (state.retired j)) →
  (∀ j, state.member j (cczTreeRoot hDepth) =
    cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState (cczTreeRoot hDepth)) →
  SupportedAwayFrom (Set.range final) blank →
  ∀ (tape : S → Str) (past : S → Transcript) (input : S → QState P.n),
  (∀ k : S, w k.2.1 k.1 ≠ 0 →
    ∃ L : OriginalCCZPhysicalBoundaryFamily R state.member R.nodes Vfy x (beforeCCZ.rounds x)
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C,
      let p := E.symm k.2.2
      let A := L.witness p
      let fresh := L.fresh p
      let order (i : TargetCCZIndex lam C) (a : Fin 3) := k.2.1 (i,a)
      ProtocolOriginalForestTargetData prior bank retained offset B.place order slots A fresh ∧
      A.run.π = k.1 ∧ tape k = A.tape ∧ past k = A.prior ∧
      A.layout.selectedPhysicalInput A.run A.jobs hDepth A.seed = chart ∧
      ∃ F : OriginalForestCleanPreparedState A hDepth,
        input k = state.operator *ᵥ F.ket slots fresh ∧ F.exterior = χ) →
  let average (z : Qubits C.outW.length) := ∑ k : S, (Fintype.card S : ℝ)⁻¹ *
    (protocolNativeRetainedFourOutput Vfy lam C P start (tape k) (past k)
      ((w k.2.1 k.1 : ℂ) • amplitudeDensity (input k)) (route z)).re
  ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
    (∀ z, 0 ≤ high z ∧ average z = q * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
    (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget

/-- Apply the order-weighted original target bound to the literal
accepted read at a visible terminal forest row. -/
theorem protocolNativeOriginalForest_visibleTarget_decompose
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained offset context seed : Str → Str} {lam : ℕ} {C : TargetCircuit}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hOut : C.outW.Nodup) (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (P : Prover) (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C)
    (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C)
    (s : NativeCCZKeyState (V lam C)) (state : R.OriginalCCZForestVisibleState P) (blank : QState (Pprep lam C).n)
    (slots : Slots lam C) (aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C))))
    (w : Orders lam C → Equiv.Perm (Positions (V lam C)) → ℝ)
    (hPos : ∀ o π, 0 ≤ w o π) (hUnit : ∀ o π, w o π ≤ 1) :
    ProtocolNativeOriginalForestVisibleTargetSpec (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      prior bank retained offset P R B hJobs hRoster hDepth s state blank split tracks slots w := by
  delta ProtocolNativeOriginalForestVisibleTargetSpec
  intro x start count v chart geom final χ budget S E route hClock hCommon hCount hOffset hRetired hMember hBlank
    tape past input hRows average
  have hBudget := protocolNativeOriginalForest_visibleTargetReference P R B hJobs hRoster hDepth s state blank
    hOut split tracks hMember hRetired hBlank
  let cap := Vfy.msgBound x
  let widths := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
  let ρ (k : S) := (w k.2.1 k.1 : ℂ) • amplitudeDensity (input k)
  let next (k : S) (tr : Transcript) := (Vfy.next (Vfy.view x (tape k) tr)).take cap
  let answer (k : S) (tr : Transcript) := Vfy.output (Vfy.view x (tape k) tr)
  have hLiteral (k : S) (z : Qubits C.outW.length) :
      protocolNativeRetainedFourOutput Vfy lam C P start (tape k) (past k) (ρ k) (route z) =
        nativeAcceptedOutput P (next k) (answer k) start count (past k) (ρ k) (List.ofFn z) := by
    let decode (tr : Transcript) := (answer k tr).bind (fun s => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s))
    have hDecode : decode = fun tr => nativeOutputWord (compiledTargetCircuit lam C).outW.length (answer k tr) := by
      funext tr
      cases h : answer k tr <;> simp [decode,h,nativeOutputWord]
    have hLen : Vfy.rounds x-start = count := by rw [hClock,Nat.add_sub_cancel_left]
    change nativeAcceptedOutput P (next k) decode start (Vfy.rounds x-start) (past k) (ρ k) (route z) = _
    rw [hLen,hDecode,targetNativeAcceptedOutput_compiled_decode lam C P (next k) (answer k) start count (past k) (ρ k) z]
  have hAverage (z : Qubits C.outW.length) : average z = ∑ k : S, (Fintype.card S : ℝ)⁻¹ *
      (nativeAcceptedOutput P (next k) (answer k) start count (past k) (ρ k) (List.ofFn z)).re :=
    Finset.sum_congr rfl fun k _ => congrArg (fun a : ℂ => (Fintype.card S : ℝ)⁻¹ * a.re) (hLiteral k z)
  by_cases hWidths : widths
  · obtain ⟨q,hq,high,hHigh,hMass⟩ := protocolNativeOriginalForestOrderWeightedTarget_decompose P hOut hContext hSeed
      hRuntime R hJobs state.member hDepth slots B.place chart state.operator χ aux state.prior w hPos hUnit
      hCommon hCount hWidths hOffset tape past input hRows
    refine ⟨q,hq,high,?_,?_⟩
    · intro z
      exact ⟨(hHigh z).1,(hAverage z).trans (hHigh z).2⟩
    · exact hMass.trans (congrArg ((2/3 : ℝ)^(3^v)*·) hBudget).le
  · have hZero (k : S) (z : Qubits C.outW.length) :
        nativeAcceptedOutput P (next k) (answer k) start count (past k) (ρ k) (List.ofFn z) = 0 := by
      by_cases hw : w k.2.1 k.1 = 0
      · simp only [ρ,hw,Complex.ofReal_zero,zero_smul,map_zero,Pi.zero_apply]
      obtain ⟨L,hData,_,hTape,hPast,_,_⟩ := hRows k hw
      let p := E.symm k.2.2
      let A := L.witness p
      let order (i : TargetCCZIndex lam C) (a : Fin 3) := k.2.1 (i,a)
      have hLast : R.nodes = A.run.nodes := congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes (D lam C))
        (hJobs.trans A.jobs.symm)
      have hTerminal := protocolOriginalForestTargetData_terminalRow hOut hContext hSeed B.place order slots A (L.fresh p)
        hData hLast hDepth
      let init := hTerminal.2.choose
      have hActual := hTerminal.2.choose_spec.2.1
      have hRead := protocolNativeLiteralTargetReadout_physicalRetained Vfy beforeCCZ prior Pprep hContext hSeed split tracks hRuntime
        lam C hOut A.tape A.prior P (ρ k) A.layout A.run A.jobs hDepth A.seed init hData.view.perm A.roster
        hTerminal.1 hOffset hActual z
      rw [if_neg hWidths] at hRead
      unfold next answer
      rw [hTape,hPast]
      exact hRead
    have hBudgetNonneg : 0 ≤ budget := by
      let Ω := nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)
      let G := state.operator * targetOriginalInitialPlacement chart hOut split tracks (targetOriginalAmbientExterior chart χ)
      have hNonneg : 0 ≤ refMass Ω G :=
        (RCLike.nonneg_iff.mp ((nativePacketUniformReference_posSemidef _).mul_mul_conjTranspose_same G).trace_nonneg).1
      exact hNonneg.trans hBudget.le
    refine ⟨0,le_rfl,fun _ => 0,?_,?_⟩
    · intro z
      refine ⟨le_rfl,?_⟩
      rw [hAverage z]
      simp only [hZero,Complex.zero_re,mul_zero,zero_mul,add_zero,Finset.sum_const_zero]
    · simp only [Finset.sum_const_zero]
      positivity

end

end QSampVerif.HNTest.NativeMeasurement
