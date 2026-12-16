import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestWeightedTarget
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalRetainedReadout

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection FourRosterReplay CCZGlobalPreparationLayout
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Selectors (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (V lam C))
private abbrev Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam past : ℕ} {C : TargetCircuit}

/-- The physical target reader shared by every clean original terminal
history at the same public chart and retained keys. -/
def originalForestPublicTargetRead {ambient : ℕ} (P : Prover) (hOut : C.outW.Nodup)
    (chart : TargetSelectedPhysicalInput (V lam C) lam C ambient)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0) ℂ)
    (start cap : ℕ) (common : Transcript) (k : TargetPhysicalSecrets (V lam C) lam C)
    (scale : ℂ) (z : Qubits C.outW.length) : ℂ :=
  let count := (targetReadRounds lam C).length
  let next (o : Selectors lam C) (tr : Transcript) :=
    (chart.command split tracks o (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (tr.length-start)).take cap
  let gate : TargetStrictGateTape lam C := (fun _ => default,fun _ => default)
  let record := gate.withOutput (fun _ => false)
  let column := k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
  if ∀ j < count, targetReadPadWidth (V lam C) lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length then
    targetPhysicalRetainedReadout hOut split tracks P cap start common next k.1 k.2.1 k.2.2
      (fun _ => scale • amplitudeDensity (G *ᵥ column)) z
  else 0

/-- The independent terminal key law carries any inherited weight in
the unit interval and charges the literal target's first-high mass. -/
theorem originalForestPublicTargetRead_decompose {ambient : ℕ} (P : Prover) (hOut : C.outW.Nodup)
    (chart : TargetSelectedPhysicalInput (V lam C) lam C ambient)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0) ℂ)
    (start cap : ℕ) (common : Transcript) (aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C))))
    (hCount : 0 < (targetReadRounds lam C).length)
    (weight : Selectors lam C → Equiv.Perm (Positions (V lam C)) → ℝ)
    (hPos : ∀ o π, 0 ≤ weight o π) (hUnit : ∀ o π, weight o π ≤ 1) :
    let S := TargetPhysicalSecrets (V lam C) lam C
    let budget := refMass (nativePacketUniformReference (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0)) G
    let average (z : Qubits C.outW.length) := ∑ k : S, (Fintype.card S : ℝ)⁻¹ *
      (originalForestPublicTargetRead P hOut chart G start cap common k (weight k.2.1 k.1) z).re
    ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ average z = q * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^V lam C)*budget := by
  intro S budget average
  let count := (targetReadRounds lam C).length
  let widths := ∀ j < count, targetReadPadWidth (V lam C) lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
  by_cases hWidths : widths
  · let next (o : Selectors lam C) (tr : Transcript) :=
      (chart.command split tracks o (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (tr.length-start)).take cap
    let gate : TargetStrictGateTape lam C := (fun _ => default,fun _ => default)
    let record := gate.withOutput (fun _ => false)
    let key (k : S) := k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
    have hRead (k : S) (z : Qubits C.outW.length) :
        originalForestPublicTargetRead P hOut chart G start cap common k (weight k.2.1 k.1) z =
        targetPhysicalRetainedReadout hOut split tracks P cap start common next k.1 k.2.1 k.2.2
          (fun _ => (weight k.2.1 k.1 : ℂ) • amplitudeDensity (G *ᵥ key k)) z := if_pos hWidths
    have hBudget : (Fintype.card (Selectors lam C) : ℝ)⁻¹ * ∑ _ : Selectors lam C, budget = budget := by
      have hn : (Fintype.card (Selectors lam C) : ℝ) ≠ 0 := by positivity
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    have hLen : start+count ≤ P.steps.length := targetNativeReadClock_complete_of_reportWidth P start cap hCount hWidths
    obtain ⟨q,hq,high,hHigh,hBound⟩ := targetPhysicalRetainedReadout_weightedOrderCleanMass hOut split tracks P cap start
      common next hLen (fun _ => G) aux record budget hBudget.le weight hPos hUnit
    refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hBound⟩
    exact (Finset.sum_congr rfl (fun k _ => congrArg (fun w : ℂ => (Fintype.card S : ℝ)⁻¹ * w.re) (hRead k z))).trans (hHigh z).2
  · have hRead (k : S) (z : Qubits C.outW.length) :
        originalForestPublicTargetRead P hOut chart G start cap common k (weight k.2.1 k.1) z = 0 := if_neg hWidths
    have hBudget : 0 ≤ budget :=
      (RCLike.nonneg_iff.mp ((nativePacketUniformReference_posSemidef _).mul_mul_conjTranspose_same G).trace_nonneg).1
    refine ⟨0,le_rfl,fun _ => 0,fun z => ⟨le_rfl,?_⟩,?_⟩
    · simp only [average,hRead,Complex.zero_re,mul_zero,Finset.sum_const_zero,zero_mul,add_zero]
    · simpa only [Finset.sum_const_zero] using mul_nonneg (by positivity : 0 ≤ (2/3 : ℝ)^(3^V lam C)) hBudget

/-- Each admitted terminal pad reader on a clean original forest
agrees with the same public physical target row at its code and target
order, including the zero read when a literal reply width is missing. -/
theorem protocolNativeOriginalForestOrderWeightedTarget_read_eq
    {prior : ClassicalVerifier} {bank context seed retained offset : Str → Str}
    (P : Prover) (hOut : C.outW.Nodup) (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (hJobs : R.jobs = Jobs lam C)
    (member : Roots R → CCZPublicMembers (D lam C)) (hDepth : 0 < D lam C) (slots : Slots lam C)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (chart : TargetSelectedPhysicalInput (V lam C) lam C (Pprep lam C).n)
    (K : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (χ : QState (Pprep lam C).n)
    (common : Transcript) (hCommon : common.length = prior.rounds (commonInput lam C))
    (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (k : TargetPhysicalSecrets (V lam C) lam C)
    (L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy (commonInput lam C) (beforeCCZ.rounds (commonInput lam C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C) :
    let x := commonInput lam C
    let start := prior.rounds x
    let cap := Vfy.msgBound x
    let count := (targetReadRounds lam C).length
    let p := (R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member).symm k.2.2
    let A := L.witness p
    let fresh := L.fresh p
    let orders (i : TargetCCZIndex lam C) (a : Fin 3) := k.2.1 (i,a)
    let data := ProtocolOriginalForestTargetData prior bank retained offset place orders slots A fresh
    let G := K * targetOriginalInitialPlacement chart hOut split tracks (targetOriginalAmbientExterior chart χ)
    data → A.run.π = k.1 → A.layout.selectedPhysicalInput A.run A.jobs hDepth A.seed = chart →
    ∀ F : OriginalForestCleanPreparedState A hDepth, F.exterior = χ →
    ∀ (scale : ℂ) (z : Qubits C.outW.length),
      nativeAcceptedOutput P A.next (fun tr => Vfy.output (Vfy.view x A.tape tr)) start count A.prior
          (scale • amplitudeDensity (K *ᵥ F.ket slots fresh)) (List.ofFn z) =
        originalForestPublicTargetRead P hOut chart G start cap common k scale z := by
  intro x start cap count p A fresh orders data G hData hCode hChart F hExterior scale z
  let next (o : Selectors lam C) (tr : Transcript) :=
    (chart.command split tracks o (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (tr.length-start)).take cap
  let gate : TargetStrictGateTape lam C := (fun _ => default,fun _ => default)
  let record := gate.withOutput (fun _ => false)
  let column := k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
  let oldChart := A.layout.selectedPhysicalInput A.run A.jobs hDepth A.seed
  have hLast : R.nodes = A.run.nodes := congrArg
    (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes (D lam C)) (hJobs.trans A.jobs.symm)
  obtain ⟨hLength,initial,hKeys,hView,hKet⟩ :=
    protocolOriginalForestTargetData_terminalRow hOut hContext hSeed place orders slots A fresh hData hLast hDepth
  let oldKey := A.layout.selectedPadInput A.run A.jobs hDepth A.seed initial
  have hPads : oldKey = k.2.2 :=
    (OriginalCCZPhysicalBoundaryFamily.selectedPadInput_eq_of_terminal R member L hDepth slots
      p initial hData.fresh_eq hKeys).trans ((R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member).apply_symm_apply _)
  let oldOuter := K * targetOriginalInitialPlacement oldChart hOut split tracks (targetOriginalAmbientExterior oldChart F.exterior)
  let Θ (π : Equiv.Perm (Positions (V lam C))) (key : TargetPhysicalPadInput (V lam C) lam C) :=
    key.initialCipherColumn hOut π split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
  have hDensity : amplitudeDensity (K *ᵥ F.ket slots fresh) = amplitudeDensity (oldOuter *ᵥ Θ A.run.π oldKey) :=
    (hKet F.fault F.clear F.low F.clean F.retired F.blank F.retiredSupport F.blankSupport record P.n K).1
  have hOuter : oldOuter = G := by
    change K * targetOriginalInitialPlacement oldChart hOut split tracks (targetOriginalAmbientExterior oldChart F.exterior) = _
    rw [show oldChart = chart from hChart,hExterior]
  let ρ := scale • amplitudeDensity (K *ᵥ F.ket slots fresh)
  have hρ : ρ = scale • amplitudeDensity (G *ᵥ column) := congrArg (scale • ·)
    (hDensity.trans (congrArg₂ (fun M u => amplitudeDensity (M *ᵥ u)) hOuter (congrArg₂ Θ hCode hPads)))
  have hAccept := protocolNativeLiteralTargetReadout_physicalRetained Vfy beforeCCZ prior Pprep hContext hSeed split tracks hRuntime
    lam C hOut A.tape A.prior P ρ A.layout A.run A.jobs hDepth A.seed initial hData.view.perm A.roster hLength hOffset hView z
  let actualOrder (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder (targetInstructionRosterBase lam C i.1.val.val)
    (protocolDistillationOrderTable lam C (offset x).length A.tape) i.2
  have hOrder : actualOrder = k.2.1 := funext fun i => congrFun (hData.orders_eq i.1) i.2
  let width := ∀ j < count, targetReadPadWidth (V lam C) lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
  change _ = (if width then targetPhysicalRetainedReadout hOut split tracks P cap start common next k.1 k.2.1 k.2.2
    (fun _ => scale • amplitudeDensity (G *ᵥ column)) z else 0)
  change _ = (if width then targetPhysicalRetainedReadout hOut split tracks P cap start A.prior
      (fun s tr => (oldChart.command split tracks s (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
        (tr.length-start)).take cap) A.run.π actualOrder oldKey (fun _ => ρ) z else 0) at hAccept
  by_cases hWidth : width
  · have hSame : A.prior.length = common.length := hLength.trans hCommon.symm
    let command (s : Selectors lam C) (len : ℕ) :=
      (chart.command split tracks s (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (len-start)).take cap
    have hPast := targetPhysicalRetainedReadout_prefix_eq_of_length hOut split tracks P cap start A.prior common
      hSame command k.1 k.2.1 k.2.2
    rw [if_pos hWidth,show oldChart = chart from hChart,hCode,hOrder,hPads] at hAccept
    rw [if_pos hWidth]
    exact hAccept.trans ((congrArg (fun f => f (fun _ => ρ) z) hPast).trans (congrArg
      (fun input => targetPhysicalRetainedReadout hOut split tracks P cap start common next k.1 k.2.1 k.2.2 (fun _ => input) z) hρ))
  · rw [if_neg hWidth] at hAccept ⊢
    exact hAccept

/-- On a fixed visible clean-forest cell, the exact independent
original code, target order, and terminal pad average has the literal
clean target law and its quantitative first-high exception. The original
clean weight may depend on both its hidden code and private target order. -/
theorem protocolNativeOriginalForestOrderWeightedTarget_decompose
    {prior : ClassicalVerifier} {bank context seed retained offset : Str → Str}
    (P : Prover) (hOut : C.outW.Nodup) (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (hJobs : R.jobs = Jobs lam C)
    (member : Roots R → CCZPublicMembers (D lam C)) (hDepth : 0 < D lam C) (slots : Slots lam C)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (chart : TargetSelectedPhysicalInput (V lam C) lam C (Pprep lam C).n)
    (K : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (χ : QState (Pprep lam C).n)
    (aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C))))
    (common : Transcript) (w : ((TargetCCZIndex lam C × Fin 3) → Bool) → Equiv.Perm (Positions (V lam C)) → ℝ)
    (hPos : ∀ o π, 0 ≤ w o π) (hUnit : ∀ o π, w o π ≤ 1) :
    let x := commonInput lam C
    let cap := Vfy.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let v := V lam C
    let st := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let S := TargetPhysicalSecrets v lam C
    let Live := R.originalCCZForestSlots lam C R.nodes member
    let E := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member
    let η := targetOriginalAmbientExterior chart χ
    let G := K * targetOriginalInitialPlacement chart hOut split tracks η
    let budget := refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) G
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    offset x = unary (offset x).length →
    ∀ (tape : S → Str) (past : S → Transcript) (input : S → QState P.n),
      (∀ k : S, w k.2.1 k.1 ≠ 0 →
        ∃ L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x st g r split tracks lam C,
          let p : Live → Pad (Positions v) := E.symm k.2.2
          let A := L.witness p
          let fresh := L.fresh p
          let orders (i : TargetCCZIndex lam C) (a : Fin 3) := k.2.1 (i,a)
          ProtocolOriginalForestTargetData prior bank retained offset place orders slots A fresh ∧
          A.run.π = k.1 ∧ tape k = A.tape ∧ past k = A.prior ∧
          A.layout.selectedPhysicalInput A.run A.jobs hDepth A.seed = chart ∧
          ∃ F : OriginalForestCleanPreparedState A hDepth,
            input k = K *ᵥ F.ket slots fresh ∧ F.exterior = χ) →
      let born (k : S) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (Vfy.next (Vfy.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := Vfy.output (Vfy.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) ((w k.2.1 k.1 : ℂ) • amplitudeDensity (input k)) (List.ofFn z)).re
      let average (z : Qubits C.outW.length) := ∑ k : S, (Fintype.card S : ℝ)⁻¹ * born k z
      ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ average z = q * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x cap start count v st g r S Live E η G budget hCommon hCount hWidths hOffset tape past input hRows born average
  let next (o : Selectors lam C) (tr : Transcript) := (chart.command split tracks o g r (tr.length-start)).take cap
  let gateRecord : TargetStrictGateTape lam C := (fun _ => default,fun _ => default)
  let record := gateRecord.withOutput (fun _ => false)
  let column (k : S) := k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
  let retainedMass (k : S) (z : Qubits C.outW.length) :=
    (targetPhysicalRetainedReadout hOut split tracks P cap start common next k.1 k.2.1 k.2.2
      (fun _ => (w k.2.1 k.1 : ℂ) • amplitudeDensity (G *ᵥ column k)) z).re
  let W (k : S) (hw : w k.2.1 k.1 ≠ 0) := (hRows k hw).choose
  let pad (k : S) : Live → Pad (Positions v) := E.symm k.2.2
  let A (k : S) (hw : w k.2.1 k.1 ≠ 0) := (W k hw).witness (pad k)
  let fresh (k : S) (hw : w k.2.1 k.1 ≠ 0) := (W k hw).fresh (pad k)
  let order (k : S) (i : TargetCCZIndex lam C) (a : Fin 3) := k.2.1 (i,a)
  have data (k : S) (hw : w k.2.1 k.1 ≠ 0) :
      ProtocolOriginalForestTargetData prior bank retained offset place (order k) slots (A k hw) (fresh k hw) :=
    (hRows k hw).choose_spec.1
  have code (k : S) (hw : w k.2.1 k.1 ≠ 0) : (A k hw).run.π = k.1 := (hRows k hw).choose_spec.2.1
  have tapeEq (k : S) (hw : w k.2.1 k.1 ≠ 0) : tape k = (A k hw).tape := (hRows k hw).choose_spec.2.2.1
  have pastEq (k : S) (hw : w k.2.1 k.1 ≠ 0) : past k = (A k hw).prior := (hRows k hw).choose_spec.2.2.2.1
  have chartEq (k : S) (hw : w k.2.1 k.1 ≠ 0) :
      (A k hw).layout.selectedPhysicalInput (A k hw).run (A k hw).jobs hDepth (A k hw).seed = chart :=
    (hRows k hw).choose_spec.2.2.2.2.1
  let hState (k : S) (hw : w k.2.1 k.1 ≠ 0) := (hRows k hw).choose_spec.2.2.2.2.2
  let F (k : S) (hw : w k.2.1 k.1 ≠ 0) := (hState k hw).choose
  have hLast (k : S) (hw : w k.2.1 k.1 ≠ 0) : R.nodes = (A k hw).run.nodes :=
    congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes (D lam C)) (hJobs.trans (A k hw).jobs.symm)
  let out (k : S) (hw : w k.2.1 k.1 ≠ 0) := protocolOriginalForestTargetData_terminalRow hOut hContext hSeed
    place (order k) slots (A k hw) (fresh k hw) (data k hw) (hLast k hw) hDepth
  let init (k : S) (hw : w k.2.1 k.1 ≠ 0) := (out k hw).2.choose
  have keyEq (k : S) (hw : w k.2.1 k.1 ≠ 0) :
      (A k hw).layout.selectedPadInput (A k hw).run (A k hw).jobs hDepth (A k hw).seed (init k hw) = k.2.2 := by
    have hp := OriginalCCZPhysicalBoundaryFamily.selectedPadInput_eq_of_terminal R member (W k hw) hDepth slots
      (pad k) (init k hw) (data k hw).fresh_eq (out k hw).2.choose_spec.1
    exact hp.trans (E.apply_symm_apply _)
  have hRow (k : S) (z : Qubits C.outW.length) : born k z = retainedMass k z := by
    by_cases hw : w k.2.1 k.1 = 0
    · simp only [born,retainedMass,hw,Complex.ofReal_zero,zero_smul,map_zero,Pi.zero_apply,Complex.zero_re]
      change 0 = ((targetPhysicalRetainedReadout hOut split tracks P cap start common next k.1 k.2.1 k.2.2) 0 z).re
      rw [map_zero,Pi.zero_apply,Complex.zero_re]
    let B := A k hw
    let state := F k hw
    let oldChart := B.layout.selectedPhysicalInput B.run B.jobs hDepth B.seed
    let oldKey := B.layout.selectedPadInput B.run B.jobs hDepth B.seed (init k hw)
    let oldExterior := state.exterior
    let oldOuter := K * targetOriginalInitialPlacement oldChart hOut split tracks (targetOriginalAmbientExterior oldChart oldExterior)
    let Θ (π : Equiv.Perm (Positions v)) (key : TargetPhysicalPadInput v lam C) :=
      key.initialCipherColumn hOut π split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
    have hd : amplitudeDensity (K *ᵥ state.ket slots (fresh k hw)) =
        amplitudeDensity (oldOuter *ᵥ Θ B.run.π oldKey) :=
      ((out k hw).2.choose_spec.2.2 state.fault state.clear state.low state.clean state.retired state.blank
        state.retiredSupport state.blankSupport record P.n K).1
    have hInput : input k = K *ᵥ state.ket slots (fresh k hw) := (hState k hw).choose_spec.1
    have hOuter : oldOuter = G := by
      change K * targetOriginalInitialPlacement oldChart hOut split tracks (targetOriginalAmbientExterior oldChart oldExterior) = _
      rw [show oldChart = chart from chartEq k hw,show oldExterior = χ from (hState k hw).choose_spec.2]
    have hColumn : Θ B.run.π oldKey = column k := congrArg₂ Θ (code k hw) (keyEq k hw)
    let ρ := (w k.2.1 k.1 : ℂ) • amplitudeDensity (input k)
    have hρ : ρ = (w k.2.1 k.1 : ℂ) • amplitudeDensity (G *ᵥ column k) :=
      congrArg ((w k.2.1 k.1 : ℂ) • ·) ((congrArg amplitudeDensity hInput).trans
        (hd.trans (congrArg₂ (fun M u => amplitudeDensity (M *ᵥ u)) hOuter hColumn)))
    have hView := (out k hw).2.choose_spec.2.1
    have hAccept := protocolNativeLiteralTargetReadout_physicalRetained Vfy beforeCCZ prior Pprep hContext hSeed split tracks hRuntime
      lam C hOut B.tape B.prior P ρ B.layout B.run B.jobs hDepth B.seed (init k hw)
      (data k hw).view.perm B.roster (out k hw).1 hOffset hView z
    let actualOrder (i : TargetCCZIndex lam C × Fin 3) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.1.val.val)
        (protocolDistillationOrderTable lam C (offset x).length B.tape) i.2
    have hOrder : actualOrder = k.2.1 := funext fun i => congrFun ((data k hw).orders_eq i.1) i.2
    have hExact :
        nativeAcceptedOutput P B.next (fun t => Vfy.output (Vfy.view x B.tape t)) start count B.prior ρ (List.ofFn z) =
          targetPhysicalRetainedReadout hOut split tracks P cap start B.prior next k.1 k.2.1 k.2.2 (fun _ => ρ) z := by
      change _ = (if _ then targetPhysicalRetainedReadout hOut split tracks P cap start B.prior
        (fun s tr => (oldChart.command split tracks s g r (tr.length-start)).take cap) B.run.π actualOrder oldKey
        (fun _ => ρ) z else 0) at hAccept
      rw [if_pos hWidths,show oldChart = chart from chartEq k hw,code k hw,hOrder,show oldKey = k.2.2 from keyEq k hw] at hAccept
      exact hAccept
    have hSame : B.prior.length = common.length := (out k hw).1.trans hCommon.symm
    let command (s : Selectors lam C) (len : ℕ) := (chart.command split tracks s g r (len-start)).take cap
    have hPast := targetPhysicalRetainedReadout_prefix_eq_of_length hOut split tracks P cap start B.prior common
      hSame command k.1 k.2.1 k.2.2
    unfold born retainedMass
    rw [tapeEq k hw,pastEq k hw]
    change (nativeAcceptedOutput P B.next (fun t => Vfy.output (Vfy.view x B.tape t)) start count B.prior ρ (List.ofFn z)).re = _
    rw [hExact,show targetPhysicalRetainedReadout hOut split tracks P cap start B.prior next k.1 k.2.1 k.2.2 =
      targetPhysicalRetainedReadout hOut split tracks P cap start common next k.1 k.2.1 k.2.2 from hPast,hρ]
  have hBudget : (Fintype.card (Selectors lam C) : ℝ)⁻¹ * ∑ _ : Selectors lam C, budget = budget := by
    have hn : (Fintype.card (Selectors lam C) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  have hLen : start+count ≤ P.steps.length := targetNativeReadClock_complete_of_reportWidth P start cap hCount hWidths
  obtain ⟨q,hq,high,hHigh,hBound⟩ := targetPhysicalRetainedReadout_weightedOrderCleanMass hOut split tracks P cap start
    common next hLen (fun _ => G) aux record budget hBudget.le w hPos hUnit
  refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hBound⟩
  exact (Finset.sum_congr rfl (fun k _ => congrArg ((Fintype.card S : ℝ)⁻¹ * ·) (hRow k z))).trans (hHigh z).2

end

end QSampVerif.HNTest.NativeMeasurement
