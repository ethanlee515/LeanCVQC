import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonHigh
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadFamilyTelescope
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonStages

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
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

/-- The run at the actual original private code, CCZ orders, and target
orders on the common placed graph and forest. -/
abbrev originalForestCoupledRun (π : Code (V lam C)) (a : Control R) (s : Target lam C) :=
  R.withSecrets π (originalForestCommonOrderWord R hJobs s other a) (List.length_ofFn.trans hLength)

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

/-- Each coupled startup label selects a genuine optional original
post-decoration family for every actual key. -/
abbrev OriginalForestCoupledFamilies :=
  ∀ (π : Code (V lam C)) (a : Control R) (s : Target lam C), H π → Option
    (OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      (originalForestCoupledRun R hJobs hLength other π a s) place (fun i g => s (i,g)) slots initial.member 0)

variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other place slots initial H)

/-- The common visible startup state placed on one actual private run. -/
abbrev originalForestCoupledInitial (π : Code (V lam C)) (a : Control R) (s : Target lam C) :=
  initial.rebase (T := originalForestCoupledRun R hJobs hLength other π a s) rfl

/-- The strict original hidden histories at a visible prefix and private key. -/
abbrev originalForestCoupledHidden (π : Code (V lam C)) (a : Control R) (s : Target lam C)
    (k : ℕ) (p : Prefix beforeCCZ lam C P k) :=
  let T := originalForestCoupledRun R hJobs hLength other π a s
  T.OriginalCCZForestHiddenPrefix split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf (originalForestCoupledInitial R hJobs hLength other initial π a s) π (H π) k p

/-- The original startup label of a strict hidden history. -/
abbrev originalForestCoupledSource (π : Code (V lam C)) (a : Control R) (s : Target lam C)
    (k : ℕ) (p : Prefix beforeCCZ lam C P k) (z : originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks)
      R hJobs hLength other leaf initial H π a s k p) :=
  let T := originalForestCoupledRun R hJobs hLength other π a s
  T.originalCCZForestHiddenInitial split tracks (start beforeCCZ lam C) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf (originalForestCoupledInitial R hJobs hLength other initial π a s) (H π) k p z

/-- The low history weight, restricted to compatible disclosed orders. -/
def originalForestCoupledGuardedWeight (π : Code (V lam C)) (a : Control R) (s : Target lam C)
    (k : ℕ) (p : Prefix beforeCCZ lam C P k) (z : originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks)
      R hJobs hLength other leaf initial H π a s k p) :=
  let T := originalForestCoupledRun R hJobs hLength other π a s
  let initial' := originalForestCoupledInitial R hJobs hLength other initial π a s
  let st := start beforeCCZ lam C
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let cap := Vfy.msgBound (commonInput lam C)
  if T.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' (H π)
      (originalForestPrivateOrder (R := T)) k p z then
    T.originalCCZForestHiddenWeight split tracks st g r cap leaf initial' (H π) (base π) (weight π) fallback k p z
  else 0

/-- The exact per-key read immediately after the original four-code
decoration stage, with the coupled startup weights. -/
def originalForestCoupledKeyRead (π : Code (V lam C)) (a : Control R) (s : Target lam C) (o : Output lam C) : ℝ :=
  ∑ h : H π, weight π h * (originalForestActualRead (R := originalForestCoupledRun R hJobs hLength other π a s) (place := place) (orders := fun i g => s (i,g)) (slots := slots) spec leaf (originalForestCoupledInitial R hJobs hLength other initial π a s)
    (family π a s h) fresh blank (H π) (base π) fallback 0 () h o).re

/-- A stopped summand of the exact per-key original chronological fold. -/
def originalForestCoupledKeyStopped (π : Code (V lam C)) (a : Control R) (s : Target lam C)
    (k : ℕ) (p : Prefix beforeCCZ lam C P k) (o : Output lam C) : ℝ :=
  ∑ z : originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s k p,
    originalForestCoupledGuardedWeight (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial fallback H base weight π a s k p z *
    (originalForestActualStopped (R := originalForestCoupledRun R hJobs hLength other π a s) (place := place) (orders := fun i g => s (i,g)) (slots := slots) spec leaf (originalForestCoupledInitial R hJobs hLength other initial π a s)
      (family π a s (originalForestCoupledSource (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s k p z))
      fresh blank (H π) (base π) fallback k p z o).re

/-- A terminal summand of the exact per-key original chronological fold. -/
def originalForestCoupledKeyTerminal (π : Code (V lam C)) (a : Control R) (s : Target lam C)
    (p : Prefix beforeCCZ lam C P R.nodes) (o : Output lam C) : ℝ :=
  ∑ z : originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s R.nodes p,
    originalForestCoupledGuardedWeight (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial fallback H base weight π a s R.nodes p z *
    (originalForestActualRead (R := originalForestCoupledRun R hJobs hLength other π a s) (place := place) (orders := fun i g => s (i,g)) (slots := slots) spec leaf (originalForestCoupledInitial R hJobs hLength other initial π a s)
      (family π a s (originalForestCoupledSource (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s R.nodes p z))
      fresh blank (H π) (base π) fallback R.nodes p z o).re

/-- The independent private target-order, code, and chronological
CCZ-order average. -/
def originalForestCoupledMean (f : Code (V lam C) → Control R → Target lam C → ℝ) : ℝ :=
  (Fintype.card (Target lam C) : ℝ)⁻¹ * ∑ s : Target lam C,
    (Fintype.card (Code (V lam C)) : ℝ)⁻¹ * ∑ π : Code (V lam C),
      (Fintype.card (Control R) : ℝ)⁻¹ * ∑ a : Control R, f π a s

/-- The uniform private-key mean of the coupled original startup read. -/
def originalForestCoupledRead (o : Output lam C) : ℂ :=
  (originalForestCoupledMean R (fun π a s =>
    originalForestCoupledKeyRead R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s o) : ℝ)

/-- The stopped original read at a fixed visible prefix, averaged over
the original independent private keys. -/
def originalForestCoupledStopped (k : ℕ) (p : Prefix beforeCCZ lam C P k) (o : Output lam C) : ℝ :=
  originalForestCoupledMean R (fun π a s =>
    originalForestCoupledKeyStopped R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s k p o)

/-- The common original terminal read before summing visible prefixes. -/
def originalForestCoupledTerminal (p : Prefix beforeCCZ lam C P R.nodes) (o : Output lam C) : ℝ :=
  originalForestCoupledMean R (fun π a s =>
    originalForestCoupledKeyTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s p o)

end

end QSampVerif.HNTest.NativeMeasurement
