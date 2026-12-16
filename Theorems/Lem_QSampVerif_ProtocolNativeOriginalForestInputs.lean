import Theorems.Lem_QSampVerif_ProtocolNativeOriginalHonestPair
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourLeafAverage
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualPrefix
import Theorems.Lem_QSampVerif_ProtocolNativeFullPositiveReadout

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RealCompilerLayout Distillation TriorthogonalCCZ HonestSourceEval FourRosterReplay UnaryTupleArithmetic
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolRosterPlansFromTape

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Ref (lam : ℕ) (C : TargetCircuit) := (OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → Bool) × Unit


theorem originalNativeForest_depths (lam : ℕ) (C : TargetCircuit) :
    1 ≤ TargetOriginalCodeLevel lam C ∧ 0 < TargetOriginalTreeDepth lam C := by
  let μ := protocolScale lam C.encode.length
  have hμ : 2 ≤ μ := by
    unfold μ protocolScale
    have h : 0 < Nat.clog 2 (C.encode.length + 2) := Nat.clog_pos (by decide) (by omega)
    omega
  have hEight : 8 ≤ μ^3 := Nat.pow_le_pow_left hμ 3
  have hCube : 1 < μ^3 := by omega
  exact ⟨Nat.clog_pos (by decide) hCube,Nat.clog_pos (by decide) (by omega)⟩
/-- Recover the original Four start witnesses and the CCZ runtime from the
compiled verifier's actual preparation and target continuations. -/
theorem protocolNativeOriginalForest_inputs
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : Vfy.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hOriginalFour : ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (hNextPrior : ∀ tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → Vfy.next (Vfy.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptFront : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (hPrior : prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C) :
    let slots := protocolFourSlots_fit lam C
    let hDepth := (originalNativeForest_depths lam C).2
    (∀ tape, ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior Vfy Pprep (Ref := Ref lam C)
      suffix offset physicalBase family lam C P tape) ∧
    (∀ tape, ProtocolNativeOriginalGraphFourWeightedStartSumSpec (S := S) (b := b) (front := front)
      (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix)
      (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained)
      (family := family) (split := split) (tracks := tracks) lam C P tape slots hDepth) ∧
    (prior.rounds (commonInput lam C) = beforeCCZ.rounds (commonInput lam C)+protocolCCZDistillationRounds lam C) ∧
    Nonempty (OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
      (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (lam := lam) (C := C)) := by
  intro slots hDepth
  have four := fun tape => protocolNativeOriginalFour_leafAverage_clean (Ref := Ref lam C) hFront hAuth hLayout hCCZ
    hCap hFrontCap hOriginalFour hContext hSeed hRuntime lam C hOut P tape hNextPrior hAcceptFront hAcceptPrior
  obtain ⟨reveal,fourContext,bounds,send,check,fourSend,fourCheck,terminalSend,terminalCommand,
    hCB,hState,hRoute,hTerminal,hTerminalRoute,hFourContext,hFit,hBounds,hReveal⟩ := hOriginalFour
  have hGates : 2*(3*7^V lam C) ≤ protocolFourGateSlots lam C := by
    change 2*(3*7^V lam C) ≤ 195*(3*7^V lam C)
    exact Nat.mul_le_mul_right _ (by decide)
  have start := fun tape => protocolNativeGraphFour_admittedPadStarts hFront hAuth hLayout hCCZ hCap hFrontCap
    hCB hState hRoute hTerminal hTerminalRoute hFourContext hSeed lam C P tape (hBounds lam C).2.2 hGates
  have prepare := fun tape => protocolNativeOriginalGraphFour_weightedStartSum lam C P tape
    (protocolNativeGraphFourPassingCCZ (S := S) (b := b) (V := Vfy) (Ref := Unit)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (family := family) hCCZ hState lam C P tape)
    (start tape) slots hDepth hSeed
  have hClock : prior.rounds (commonInput lam C) = beforeCCZ.rounds (commonInput lam C)+protocolCCZDistillationRounds lam C := by
    simp only [hPrior,hCCZ.2.2.2.1 lam C,protocolThroughCCZRounds,Nat.add_assoc]
  have hOff : offset (commonInput lam C) = unary (offset (commonInput lam C)).length := by
    have hh := (hFront lam C []).2.2.2.2.1
    rw [hh]
    simp only [unary,List.length_replicate]
  refine ⟨four,prepare,hClock,⟨hOut,hContext,hSeed,hRuntime,hDepth,hOff,hAcceptPrior,?_,?_,?_⟩⟩
  · intro n
    change (cczUseReadWord n).length*(3*7^V lam C) ≤ (3*32)*(3*7^V lam C)
    exact Nat.mul_le_mul_right _ ((cczUseReadWord_bound n).trans (by decide))
  · change 36*(3*7^V lam C) ≤ (3*32)*(3*7^V lam C)
    exact Nat.mul_le_mul_right _ (by decide)
  · change 2*(3*7^V lam C) ≤ (3*32)*(3*7^V lam C)
    exact Nat.mul_le_mul_right _ (by decide)

end

end QSampVerif.HNTest.NativeMeasurement
