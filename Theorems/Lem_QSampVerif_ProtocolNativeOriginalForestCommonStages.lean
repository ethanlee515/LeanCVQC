import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadTelescope
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleTransport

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

/-- Read the genuine actual prefix family at the common visible
physical cut without identifying its recorded verifier transcript with
any other private tape's recorded transcript. -/
def originalForestActualFamily_on_common
    (k : ℕ) (p : Visible (beforeCCZ := beforeCCZ) (P := P) (lam := lam) (C := C) k) :
    Option (Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank)
      (retained := retained) (offset := offset) (split := split) (tracks := tracks) R place order slots code orderWord hLength
      (commonAt (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial k p).member k) :=
  let S := T R code orderWord hLength
  let startState := actualInitial R initial code orderWord hLength
  let onRun := originalForestActualPrefix (R := S) spec startState leaf startFamily k p
  let e := R.originalCCZForestVisibleState_withSecrets code orderWord hLength split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf initial k p
  let h := congrArg (fun t : S.OriginalCCZForestVisibleState P => t.member) e.symm
  onRun.map (cast (congrArg (fun m => Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    R place order slots code orderWord hLength m k) h))

/-- The actual stopped read may be evaluated on the common visible
operator, residue and transcript clock with its transported clear row. -/
theorem originalForestActualStopped_on_common
    (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (H : Type) (base : H → Clear R) (fallback : RegisterBasis (V lam C) 3 → ℂ)
    (j : Roots R) (node : CCZTreeNode (D lam C))
    (p : Visible (beforeCCZ := beforeCCZ) (P := P) (lam := lam) (C := C) (R.literalForestNodeEquiv (j,node)).val)
    (z : NativeCCZRun.OriginalCCZForestHiddenPrefix (R := T R code orderWord hLength) split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C))
      leaf (actualInitial R initial code orderWord hLength) code H (R.literalForestNodeEquiv (j,node)).val p) :
    let S := T R code orderWord hLength
    let startup := actualInitial R initial code orderWord hLength
    let k := (R.literalForestNodeEquiv (j,node)).val
    let state := commonAt (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial k p
    let clear := NativeCCZRun.originalCCZForestHiddenClear (R := S) split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf startup code H base fallback k p z
    originalForestActualStopped (R := S) spec leaf startup startFamily fresh blank H base fallback k p z =
      originalForestActualStoppedOn (R := S) spec state.member j node
        (originalForestActualFamily_on_common R place order slots spec leaf initial code orderWord hLength startFamily k p)
        state.prior state.operator clear fresh state.retired blank leaf := by
  intro S startup k state clear
  have hStop := originalForestActualStopped_at (R := S) spec leaf startup startFamily fresh blank H base fallback j node p z
  dsimp only at hStop
  refine hStop.trans ?_
  let actual := S.originalCCZForestVisibleState split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf startup k p
  have hState : state.rebase (T := S) rfl = actual :=
    R.originalCCZForestVisibleState_withSecrets code orderWord hLength split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf initial k p
  let K (m : Roots R → CCZPublicMembers (D lam C)) :=
    Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) R place order slots code orderWord hLength m k
  have hTransport (s : S.OriginalCCZForestVisibleState P) (hs : state.rebase (T := S) rfl = s) (A : Option (K s.member)) :
      originalForestActualStoppedOn (R := S) spec s.member j node A s.prior s.operator clear fresh s.retired blank leaf =
        originalForestActualStoppedOn (R := S) spec state.member j node (A.map (cast (congrArg K (congrArg
          (fun t : S.OriginalCCZForestVisibleState P => t.member) hs.symm)))) state.prior state.operator clear fresh state.retired blank leaf := by
    subst s
    cases A <;> rfl
  exact hTransport actual hState (originalForestActualPrefix (R := S) spec startup leaf startFamily k p)

end

end QSampVerif.HNTest.NativeMeasurement
