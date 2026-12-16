import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonTelescope
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonTerminalStages
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHiddenTransport
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestControlAlignment
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestTerminalChartTransport
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestVisibleTarget


set_option autoImplicit false
set_option maxHeartbeats 65000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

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
variable (H : Code (V lam C) → Type) [hiddenFintype : ∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear R) (weight : ∀ π, H π → ℝ)

variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other place slots initial H)

variable (p : Prefix beforeCCZ lam C P R.nodes)

namespace OriginalForestTerminalData

abbrev template (π : Code (V lam C)) := R.withSecrets π R.orders R.orderLength
abbrev templateStart (π : Code (V lam C)) := initial.rebase (T := template R π) rfl
abbrev st := start beforeCCZ lam C
abbrev gates := protocolFourGateSlots lam C
abbrev reports := protocolFourReportSlots lam C
abbrev cap := Vfy.msgBound (commonInput lam C)

/-- At the terminal cut, index strict hidden rows on the fixed-code
physical chart before assigning the private original control tape. -/
abbrev OriginalForestTerminalHidden (π : Code (V lam C)) :=
  (template R π).OriginalCCZForestHiddenPrefix split tracks
    (st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (gates (lam := lam) (C := C)) (reports (lam := lam) (C := C))
    (cap (Vfy := Vfy) (lam := lam) (C := C)) leaf (templateStart R initial π) π (H π) R.nodes p

noncomputable instance (π : Code (V lam C)) : Fintype
    (OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π) := by
  letI : Fintype (H π) := hiddenFintype π
  exact NativeCCZRun.instFintypeOriginalCCZForestHiddenPrefix (R := template R π) split tracks (start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C))
    leaf (templateStart R initial π) π (H π) R.nodes p

abbrev terminalState := R.originalCCZForestVisibleState split tracks
  (st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (gates (lam := lam) (C := C)) (reports (lam := lam) (C := C)) (cap (Vfy := Vfy) (lam := lam) (C := C)) leaf initial R.nodes p

/-- The recovered full original control word of a terminal hidden row. -/
abbrev originalForestTerminalRecover (π : Code (V lam C))
    (z : OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π)
    (i : Fin R.nodes) : Pick :=
  (NativeCCZRun.originalNodeSelectedOrderEquiv
    (NativeCCZRun.originalCCZForestHiddenLabels (R := template (Pprep := Pprep) R π) split tracks (start beforeCCZ lam C)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C))
      leaf (templateStart (Pprep := Pprep) R initial π) (H π) R.nodes p z i)).symm
    (NativeCCZRun.originalCCZForestDisclosedOrders (start beforeCCZ lam C) R.nodes p i)

abbrev terminalStartup (π : Code (V lam C))
    (z : OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π) :=
  (template R π).originalCCZForestHiddenInitial split tracks (st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (gates (lam := lam) (C := C)) (reports (lam := lam) (C := C))
    (cap (Vfy := Vfy) (lam := lam) (C := C)) leaf (templateStart R initial π) (H π) R.nodes p z

abbrev terminalClear (π : Code (V lam C))
    (z : OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π) :=
  (template R π).originalCCZForestHiddenClear split tracks (st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (gates (lam := lam) (C := C)) (reports (lam := lam) (C := C))
    (cap (Vfy := Vfy) (lam := lam) (C := C)) leaf (templateStart R initial π) π (H π) (base π) fallback R.nodes p z

abbrev terminalWeight (π : Code (V lam C))
    (z : OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π) :=
  (template R π).originalCCZForestHiddenWeight split tracks (st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (gates (lam := lam) (C := C)) (reports (lam := lam) (C := C))
    (cap (Vfy := Vfy) (lam := lam) (C := C)) leaf (templateStart R initial π) (H π) (base π) (weight π) fallback R.nodes p z

abbrev onTerminal (π : Code (V lam C)) (a : Control R) (s : Target lam C)
    (z : OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π) :=
  let T := originalForestCoupledRun R hJobs hLength other π a s
  originalForestActualFamily_on_common R place (fun i g => s (i,g)) slots spec leaf initial π T.orders T.orderLength
    (family π a s (terminalStartup (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π z)) R.nodes p

abbrev commonTerminalRead (π : Code (V lam C)) (a : Control R) (s : Target lam C)
    (z : OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π) :=
  let T := originalForestCoupledRun R hJobs hLength other π a s
  let state := terminalState (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial p
  originalForestActualReadOn (P := P) (R := T) R.nodes state.member
    (onTerminal (beforeCCZ := beforeCCZ) R hJobs hLength other place slots spec leaf initial H family p π a s z)
    state.operator (terminalClear (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial fallback H base p π z) fresh state.retired blank


end OriginalForestTerminalData

end

end QSampVerif.HNTest.NativeMeasurement
