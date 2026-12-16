import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonStages
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTerminalEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
variable (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (code : Equiv.Perm (Positions (V lam C))) (orderWord : List Bool) (hLength : orderWord.length = R.roster.length)
private abbrev T := R.withSecrets code orderWord hLength
private abbrev start := beforeCCZ.rounds (commonInput lam C)
private abbrev Visible (k : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (V lam C) P (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))) k
private abbrev commonAt (k : ℕ) (p : Visible (beforeCCZ := beforeCCZ) (P := P) (lam := lam) (C := C) k) :=
  R.originalCCZForestVisibleState split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf initial k p
private abbrev actualInitial : (T R code orderWord hLength).OriginalCCZForestVisibleState P := initial.rebase (T := T R code orderWord hLength) rfl
private abbrev Actual (member : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    (T R code orderWord hLength) place order slots member k
variable (startFamily : Option (Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank)
  (retained := retained) (offset := offset) (split := split) (tracks := tracks) R place order slots code orderWord hLength initial.member 0))

/-- The genuine accepted read on a literal original visible prefix is
unchanged when its family is placed on the common ciphertext state. -/
theorem originalForestActualRead_on_common
    (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (H : Type) (base : H → Clear R) (fallback : RegisterBasis (V lam C) 3 → ℂ)
    (k : ℕ) (p : Visible (beforeCCZ := beforeCCZ) (P := P) (lam := lam) (C := C) k)
    (z : NativeCCZRun.OriginalCCZForestHiddenPrefix (R := T R code orderWord hLength) split tracks
      (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C))
      leaf (actualInitial R initial code orderWord hLength) code H k p) :
    let S := T R code orderWord hLength
    let startup := actualInitial R initial code orderWord hLength
    let state := commonAt (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial k p
    let clear := NativeCCZRun.originalCCZForestHiddenClear (R := S) split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf startup code H base fallback k p z
    originalForestActualRead (R := S) spec leaf startup startFamily fresh blank H base fallback k p z =
      originalForestActualReadOn (P := P) (R := S) k state.member
        (originalForestActualFamily_on_common R place order slots spec leaf initial code orderWord hLength startFamily k p)
        state.operator clear fresh state.retired blank := by
  intro S startup state clear
  let actual := S.originalCCZForestVisibleState split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf startup k p
  let F := originalForestActualPrefix (R := S) spec startup leaf startFamily k p
  change originalForestActualReadOn (P := P) (R := S) k actual.member F actual.operator clear fresh actual.retired blank = _
  have hState : state.rebase (T := S) rfl = actual :=
    R.originalCCZForestVisibleState_withSecrets code orderWord hLength split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf initial k p
  let K (m : Roots R → CCZPublicMembers (D lam C)) :=
    Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) R place order slots code orderWord hLength m k
  have hTransport (s : S.OriginalCCZForestVisibleState P) (hs : state.rebase (T := S) rfl = s) (A : Option (K s.member)) :
      originalForestActualReadOn (P := P) (R := S) k s.member A s.operator clear fresh s.retired blank =
        originalForestActualReadOn (P := P) (R := S) k state.member (A.map (cast (congrArg K (congrArg
          (fun t : S.OriginalCCZForestVisibleState P => t.member) hs.symm)))) state.operator clear fresh state.retired blank := by
    subst s
    cases A <;> rfl
  exact hTransport actual hState F

end

end QSampVerif.HNTest.NativeMeasurement
