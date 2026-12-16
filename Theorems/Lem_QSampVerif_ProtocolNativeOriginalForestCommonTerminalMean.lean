import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTerminalAverage
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestOrderWeightedTarget

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection FourRosterReplay CCZGlobalPreparationLayout
open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank retained offset : Str → Str} {lam : ℕ} {C : TargetCircuit}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}

private abbrev Actual
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (P : Prover)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    (state : R.OriginalCCZForestVisibleState P) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    R place order slots state.member R.nodes

/-- A present terminal family on any surviving strict clear history
reads the common physical target operator averaged over the remaining
original pad table. Its earlier graph, Four and CCZ witnesses may vary. -/
theorem protocolNativeOriginalForest_terminalActualCommon
    {context seed : Str → Str}
    (P : Prover) (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    (state : R.OriginalCCZForestVisibleState P) (fault : Leaf R) (clear : Clear R)
    (A : Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) R P place order slots state)
    (chart : TargetSelectedPhysicalInput (V lam C) lam C (Pprep lam C).n)
    (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n) :
    let x := commonInput lam C
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let Pad := TargetPhysicalPadInput (V lam C) lam C
    let E := R.targetOriginalCCZForestTerminalPadEquiv A.family.originalJobs spec.depth state.member
    let W (p : Pad) := A.family.witness (E.symm p)
    let χ : QState (Pprep lam C).n := fun x => (∏ j, state.retired j x) * blank x
    let G := state.operator * targetOriginalInitialPlacement chart spec.outputNodup split tracks (targetOriginalAmbientExterior chart χ)
    let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    let selector (i : TargetCCZIndex lam C × Fin 3) := order i.1 i.2
    Vfy.rounds x = start+count → state.prior.length = start →
    (∀ j, (Finset.univ.filter (fun l => fault j l = true)).card < 2^D lam C) →
    R.OriginalCCZForestClearInvariant fault R.nodes clear →
    (∀ j, (R.rootAt j).layout.TreeResidueSupported (state.member j) (R.originalCCZTreePrefix R.nodes j) (state.retired j)) →
    (∀ p : Pad, (W p).layout.selectedPhysicalInput (W p).run (W p).jobs spec.depth (W p).seed = chart) →
    (∀ a, fresh a = chart.originalFreshWire a) → SupportedAwayFrom chart.initialWires blank →
    ∀ z : Qubits C.outW.length,
      originalForestActualReadOn R.nodes state.member (some A) state.operator clear fresh state.retired blank (route z) =
        (Fintype.card Pad : ℂ)⁻¹ * ∑ p : Pad,
          originalForestPublicTargetRead P spec.outputNodup chart G start (Vfy.msgBound x) state.prior (R.π,selector,p) 1 z := by
  intro x start count Pad E W χ G route selector hClock hCommon hLow hClear hRetired hChart hFresh hBlank z
  obtain ⟨hKets,hRead⟩ := protocolNativeOriginalForest_terminalActualAverage P R place order slots state fault clear spec.depth
    A chart fresh blank hClock hLow hClear hRetired hChart hFresh hBlank
  let ψ (p : Pad) := state.operator *ᵥ R.originalCCZForestPureKet (W p).layout A.family.originalJobs R.nodes state.member
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear (occupiedPadValue (E.symm p)) order fresh state.retired blank
  let k (p : Pad) : TargetPhysicalSecrets (V lam C) lam C := (R.π,selector,p)
  let read (p : Pad) := protocolNativeRetainedFourOutput Vfy lam C P start (W p).tape (W p).prior
    (amplitudeDensity (ψ p)) (route z)
  have hCell (p : Pad) : read p = originalForestPublicTargetRead P spec.outputNodup chart G start
      (Vfy.msgBound x) state.prior (k p) 1 z := by
    obtain ⟨hCode,F,hKet,hExterior⟩ := hKets p
    let B := W p
    let decide (tr : Transcript) := Vfy.output (Vfy.view x B.tape tr)
    let decode (tr : Transcript) := (decide tr).bind (fun s => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s))
    have hDecode : decode = fun tr => nativeOutputWord (compiledTargetCircuit lam C).outW.length (decide tr) := by
      funext tr
      cases h : decide tr <;> simp [decode,h,nativeOutputWord]
    have hCount : Vfy.rounds x-start = count := by rw [hClock,Nat.add_sub_cancel_left]
    have hLiteral : read p = nativeAcceptedOutput P B.next decide start count B.prior (amplitudeDensity (ψ p)) (List.ofFn z) := by
      change nativeAcceptedOutput P B.next decode start (Vfy.rounds x-start) B.prior (amplitudeDensity (ψ p)) (route z) = _
      rw [hCount,hDecode,targetNativeAcceptedOutput_compiled_decode lam C P B.next decide start count B.prior (amplitudeDensity (ψ p)) z]
    have hData (p : Pad) := A.data (E.symm p)
    have hh := protocolNativeOriginalForestOrderWeightedTarget_read_eq P spec.outputNodup spec.contextSpec spec.seedSpec spec.runtime
      R A.family.originalJobs state.member spec.depth slots place chart state.operator χ state.prior hCommon spec.offsetEq
      (k p) A.family (hData p) hCode (hChart p) F hExterior 1 z
    exact hLiteral.trans ((congrArg (fun ψ => nativeAcceptedOutput P B.next decide start count B.prior (amplitudeDensity ψ) (List.ofFn z))
      hKet).trans (by simpa only [one_smul] using hh))
  have hApply := congrFun hRead (route z)
  change _ = (Fintype.card Pad : ℂ)⁻¹ • ((∑ p : Pad, protocolNativeRetainedFourOutput Vfy lam C P start (W p).tape (W p).prior
      (amplitudeDensity (ψ p))) (route z)) at hApply
  refine hApply.trans ?_
  simp only [smul_eq_mul,Finset.sum_apply]
  exact congrArg ((Fintype.card Pad : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun p _ => hCell p)

end

end QSampVerif.HNTest.NativeMeasurement
