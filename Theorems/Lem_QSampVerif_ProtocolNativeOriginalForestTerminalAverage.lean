import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPreparedTerminal
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualPrefix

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

/-- A true original terminal forest family supplies the actual target
read and clean target input on its original unrestricted pad book. -/
def ProtocolNativeOriginalForestTerminalAverageSpec
    (P : Prover) (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    (state : R.OriginalCCZForestVisibleState P) (fault : Leaf R) (clear : Clear R) (hDepth : 0 < D lam C)
    (A : Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) R P place order slots state)
    (chart : TargetSelectedPhysicalInput (V lam C) lam C (Pprep lam C).n)
    (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n) : Prop :=
  let x := commonInput lam C
  let start := prior.rounds x
  let count := (targetReadRounds lam C).length
  let Pad := TargetPhysicalPadInput (V lam C) lam C
  let E := R.targetOriginalCCZForestTerminalPadEquiv A.family.originalJobs hDepth state.member
  let W (p : Pad) := A.family.witness (E.symm p)
  let input (p : Pad) := state.operator *ᵥ R.originalCCZForestPureKet (W p).layout A.family.originalJobs R.nodes state.member
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear (occupiedPadValue (E.symm p)) order fresh state.retired blank
  Vfy.rounds x = start+count →
  (∀ j, (Finset.univ.filter (fun l => fault j l = true)).card < 2^D lam C) →
  R.OriginalCCZForestClearInvariant fault R.nodes clear →
  (∀ j, (R.rootAt j).layout.TreeResidueSupported (state.member j) (R.originalCCZTreePrefix R.nodes j) (state.retired j)) →
  (∀ p : Pad, (W p).layout.selectedPhysicalInput (W p).run (W p).jobs hDepth (W p).seed = chart) →
  (∀ a, fresh a = chart.originalFreshWire a) → SupportedAwayFrom chart.initialWires blank →
  (∀ p : Pad, (W p).run.π = R.π ∧
    ∃ F : OriginalForestCleanPreparedState (W p) hDepth,
      input p = state.operator *ᵥ F.ket slots (A.family.fresh (E.symm p)) ∧
      F.exterior = (fun x => (∏ j, state.retired j x) * blank x)) ∧
  originalForestActualReadOn (P := P) R.nodes state.member (some A) state.operator clear fresh state.retired blank =
    (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad,
      protocolNativeRetainedFourOutput Vfy lam C P start (W p).tape (W p).prior (amplitudeDensity (input p))

/-- The last admitted original fold read is the actual terminal target
average on the uniform physical target pad table. -/
theorem protocolNativeOriginalForest_terminalActualAverage
    (P : Prover) (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    (state : R.OriginalCCZForestVisibleState P) (fault : Leaf R) (clear : Clear R) (hDepth : 0 < D lam C)
    (A : Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) R P place order slots state)
    (chart : TargetSelectedPhysicalInput (V lam C) lam C (Pprep lam C).n)
    (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n) :
    ProtocolNativeOriginalForestTerminalAverageSpec P R place order slots state fault clear hDepth A chart fresh blank := by
  delta ProtocolNativeOriginalForestTerminalAverageSpec
  intro x start count Pad E W input hClock hLow hClear hRetired hChart hFresh hBlank
  refine ⟨?_,?_⟩
  · intro k
    let p := E.symm k
    have ⟨hWire,hExterior⟩ := protocolNativeOriginalForest_preparedTerminalGeometry R state.member hDepth A.family p
      chart fresh blank (hChart k) hFresh hBlank
    obtain ⟨F,_,_,_,_,hF,hKet⟩ := protocolNativeOriginalForest_preparedTerminal P R state blank fault clear
      hDepth slots order fresh A.family p A.geometry hLow hClear hRetired hExterior (A.data p).layout_orders hWire
    exact ⟨(A.geometry p).perm.symm,F,congrArg (state.operator *ᵥ ·) hKet,hF⟩
  let Pads := R.originalCCZForestSlots lam C R.nodes state.member → TrapCode.Pad (Positions (V lam C))
  let padFintype : Fintype Pads := Fintype.ofFinite _
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let clock := beforeCCZ.rounds x+R.nodes*cczDistillationNodeRounds
  let f (p : Pads) : Output lam C :=
    let B := A.family.witness p
    let ψ := state.operator *ᵥ R.originalCCZForestPureKet B.layout A.family.originalJobs R.nodes state.member
      g r slots clear (occupiedPadValue p) order fresh state.retired blank
    nativeAcceptedOutputLinear P B.next (protocolOriginalForestTargetOutput B) clock (start-clock+count) B.prior (amplitudeDensity ψ)
  let read (k : Pad) : Output lam C :=
    protocolNativeRetainedFourOutput Vfy lam C P start (W k).tape (W k).prior (amplitudeDensity (input k))
  have hRow (p : Pads) : f p = read (E p) := by
    let B := A.family.witness p
    have hLast : R.nodes = B.run.nodes := congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes (D lam C))
      ((A.geometry p).jobs)
    have hSuffix := protocolNativeOriginalForest_terminalRead_eq (prior := prior) P B hLast (A.data p).clock hClock
    let F (p : Pads) : Output lam C :=
      let B := A.family.witness p
      let ψ := state.operator *ᵥ R.originalCCZForestPureKet B.layout A.family.originalJobs R.nodes state.member
        g r slots clear (occupiedPadValue p) order fresh state.retired blank
      protocolNativeRetainedFourOutput Vfy lam C P start B.tape B.prior (amplitudeDensity ψ)
    have hEq : f p = F p := congrArg (fun e => e (amplitudeDensity (state.operator *ᵥ
      R.originalCCZForestPureKet B.layout A.family.originalJobs R.nodes state.member g r slots clear
        (occupiedPadValue p) order fresh state.retired blank))) hSuffix
    have hInput : F (E.symm (E p)) = read (E p) := rfl
    exact hEq.trans ((congrArg F (E.symm_apply_apply p).symm).trans hInput)
  have hSum : (∑ p : Pads, f p) = ∑ p : Pad, read p := Fintype.sum_equiv E f read hRow
  have hCard : Fintype.card Pads = Fintype.card Pad := Fintype.card_congr E
  exact congrArg₂ (fun (n : ℕ) (x : Output lam C) => (n : ℂ)⁻¹ • x) hCard hSum

/-- The surviving original code and target order averages agree with
the exact weighted independent target key average. A zero inherited
weight requires no admitted terminal family. -/
theorem protocolNativeOriginalForest_terminalWeightedMean
    (Vfy : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (start : ℕ)
    (w : ((TargetCCZIndex lam C × Fin 3) → Bool) → Equiv.Perm (Positions (V lam C)) → ℝ)
    (tape : TargetPhysicalSecrets (V lam C) lam C → Str) (past : TargetPhysicalSecrets (V lam C) lam C → Transcript)
    (input : TargetPhysicalSecrets (V lam C) lam C → QState P.n)
    (read : ((TargetCCZIndex lam C × Fin 3) → Bool) → Equiv.Perm (Positions (V lam C)) → Output lam C) :
    let Order := (TargetCCZIndex lam C × Fin 3) → Bool
    let Code := Equiv.Perm (Positions (V lam C))
    let Key := TargetPhysicalPadInput (V lam C) lam C
    let S := TargetPhysicalSecrets (V lam C) lam C
    let actual (k : S) := protocolNativeRetainedFourOutput Vfy lam C P start (tape k) (past k)
    (∀ o π, w o π ≠ 0 → read o π = (Fintype.card Key : ℂ)⁻¹ • ∑ p : Key, actual (π,o,p) (amplitudeDensity (input (π,o,p)))) →
    ∀ z : Qubits (compiledTargetCircuit lam C).outW.length,
      (∑ k : S, (Fintype.card S : ℝ)⁻¹ * (actual k ((w k.2.1 k.1 : ℂ) • amplitudeDensity (input k)) z).re) =
        (Fintype.card Code : ℝ)⁻¹ * ((Fintype.card Order : ℝ)⁻¹ * ∑ o : Order, ∑ π : Code, w o π * (read o π z).re) := by
  intro Order Code Key S actual hMean z
  let born (k : S) := (actual k (amplitudeDensity (input k)) z).re
  have hScalar (k : S) : (actual k ((w k.2.1 k.1 : ℂ) • amplitudeDensity (input k)) z).re = w k.2.1 k.1 * born k := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,born]
  have hFold (o : Order) (π : Code) :
      (Fintype.card Key : ℝ)⁻¹ * (∑ p : Key, w o π * born (π,o,p)) = w o π * (read o π z).re := by
    by_cases hw : w o π = 0
    · simp only [hw,zero_mul,Finset.sum_const_zero,mul_zero]
    have h := congrArg (fun f : Output lam C => (f z).re) (hMean o π hw)
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,← Complex.ofReal_natCast,← Complex.ofReal_inv,
      Complex.re_ofReal_mul,Complex.re_sum] at h
    rw [← Finset.mul_sum,mul_left_comm]
    exact congrArg (w o π * ·) h.symm
  calc
    _ = ∑ k : S, (Fintype.card S : ℝ)⁻¹ * (w k.2.1 k.1 * born k) :=
      Finset.sum_congr rfl fun k _ => congrArg ((Fintype.card S : ℝ)⁻¹ * ·) (hScalar k)
    _ = _ := by
      have hUniform := targetPhysicalSecrets_uniform_sum (fun k : S => w k.2.1 k.1 * born k)
      have hSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (o : Order) _ =>
        Finset.sum_congr (s₁ := Finset.univ) rfl (fun (π : Code) _ => hFold o π))
      exact hUniform.trans (congrArg (fun t : ℝ => (Fintype.card Code : ℝ)⁻¹ * ((Fintype.card Order : ℝ)⁻¹ * t)) hSum)

end

end QSampVerif.HNTest.NativeMeasurement
