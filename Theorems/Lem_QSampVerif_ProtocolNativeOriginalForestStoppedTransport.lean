import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonHigh
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonStages
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestControlAlignment
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHiddenTransport
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestWeightEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14500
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
private abbrev Pick := Fin 14 → Fin 3 → Bool

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (slots : Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (code : Equiv.Perm (Positions (V lam C)))
variable (control : Fin R.nodes → Pick) (target : TargetCCZIndex lam C × Fin 3 → Bool)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

private abbrev word := originalForestCommonOrderWord R hJobs target other control
include hLength in
private theorem wordLength : (word R hJobs control target other).length = R.roster.length := by
  unfold word originalForestCommonOrderWord
  rw [List.length_ofFn]
  exact hLength
private abbrev coded := R.withSecrets code R.orders R.orderLength
private abbrev T := R.withSecrets code (word R hJobs control target other) (wordLength R hJobs hLength control target other)
private abbrev startup := initial.rebase (T := T R hJobs hLength code control target other) rfl
private abbrev start := beforeCCZ.rounds (commonInput lam C)
private abbrev Visible (k : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (V lam C) P (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))) k
private abbrev Hidden (S : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (leaf : Leaf S)
    (state : S.OriginalCCZForestVisibleState P) (H : Type) (k : ℕ) (p : Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) (P := P) k) :=
  NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf state S.π H k p
private abbrev Actual (member : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    (T R hJobs hLength code control target other) place (fun i g => target (i,g)) slots member k
variable (H : Type) [Fintype H] (base : H → Clear R) (weight : H → ℝ)
variable (initialFamily : H → Option (Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank)
    (retained := retained) (offset := offset) (split := split) (tracks := tracks) R hJobs hLength place slots code control target other initial.member 0))
variable (fallback : RegisterBasis (V lam C) 3 → ℂ) (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (j : Roots R) (node : CCZTreeNode (D lam C))
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
variable (p : Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) (P := P) (rank R j node))

/-- At a fixed original code and full order word, the actual stopped
prefix sum transports to the common hidden alphabet, its original
startup families, and its exactly recovered earlier orders. -/
def OriginalForestStoppedPrefixTransportSpec : Prop :=
  let k := rank R j node
  let st := start (beforeCCZ := beforeCCZ) (lam := lam) (C := C)
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let cap := Vfy.msgBound (commonInput lam C)
  let A := coded R code
  let initialCode := initial.rebase (T := A) rfl
  let S := T R hJobs hLength code control target other
  let initial' := startup R hJobs hLength initial code control target other
  let state := R.originalCCZForestVisibleState split tracks st g r cap leaf initial k p
  let Common := Hidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) A leaf initialCode H k p
  let Realized := Hidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) S leaf initial' H k p
  let tape := word R hJobs control target other
  let tapeLen := wordLength R hJobs hLength control target other
  let recover (h : Common) (i : Fin k) := (NativeCCZRun.originalNodeSelectedOrderEquiv
    (NativeCCZRun.originalCCZForestHiddenLabels (R := A) split tracks st g r cap leaf initialCode H k p h i)).symm
    (NativeCCZRun.originalCCZForestDisclosedOrders st k p i)
  let localWeight (h : Common)  := A.originalCCZForestHiddenWeight split tracks st g r cap leaf initialCode H base weight fallback k p h
  let localWeight' (h : Realized) := S.originalCCZForestHiddenWeight split tracks st g r cap leaf initial' H base weight fallback k p h
  let _reindex := A.originalCCZForestHiddenReindexOnOrders tape tapeLen split tracks st g r cap leaf initialCode H k
    ((R.literalForestNodeEquiv (j,node)).isLt.le) p
  let family (h : Common) := originalForestActualFamily_on_common R place (fun i g => target (i,g)) slots spec leaf initial code tape tapeLen
    (initialFamily (NativeCCZRun.originalCCZForestHiddenInitial (R := A) split tracks st g r cap leaf initialCode H k p h)) k p
  let clear (h : Common) := NativeCCZRun.originalCCZForestHiddenClear (R := A) split tracks st g r cap leaf initialCode code H base fallback k p h
  let realized (h : Realized) := originalForestActualStopped (R := S) spec leaf initial'
    (initialFamily (NativeCCZRun.originalCCZForestHiddenInitial (R := S) split tracks st g r cap leaf initial' H k p h)) fresh blank H base fallback k p h
  let common (h : Common) := originalForestActualStoppedOn (R := S) spec state.member j node (family h)
    state.prior state.operator (clear h) fresh state.retired blank leaf
  ∀ y : Qubits (compiledTargetCircuit lam C).outW.length,
    (∑ h : Realized, if S.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' H
      (originalForestPrivateOrder (R := S)) k p h then localWeight' h * (realized h y).re else 0) =
    ∑ h : Common, if (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) = recover h
      then localWeight h * (common h y).re else 0

/-- Reindex a fixed tape's actual stopped reads onto the common
visible prefix and the exact earlier chronological order guard. -/
theorem originalForestStoppedPrefixTransport :
    OriginalForestStoppedPrefixTransportSpec R hJobs hLength place slots spec leaf initial code control target other H base weight
      initialFamily fallback fresh blank j node p := by
  delta OriginalForestStoppedPrefixTransportSpec
  intro k st g r cap A initialCode S initial' state Common Realized tape tapeLen recover localWeight localWeight' reindex family clear realized common
    y
  let left (h : Realized) := if S.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' H
    (originalForestPrivateOrder (R := S)) k p h then localWeight' h * (realized h y).re else 0
  let right (h : Common) := if (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) = recover h
    then localWeight h * (common h y).re else 0
  have hOrders : (fun i : Fin k => originalForestPrivateOrder (R := S) i.val) =
      (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) := by
    funext i
    exact originalForestPrivateOrder_reassembled R hJobs hLength code control target other ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩
  have hRow (h : Common) : left (reindex h) = right h := by
    have hVal := A.originalCCZForestHiddenValues_withOrders tape tapeLen split tracks st g r cap leaf initialCode
      H base weight fallback k (R.literalForestNodeEquiv (j,node)).isLt.le p h
    dsimp only at hVal
    have hStartup := A.originalCCZForestHiddenInitial_reindex tape tapeLen split tracks st g r cap leaf initialCode
      H k (R.literalForestNodeEquiv (j,node)).isLt.le p h
    dsimp only at hStartup
    have hCompat := NativeCCZRun.originalCCZForestHiddenCompatible_iff (R := S) split tracks st g r cap leaf initial'
      H (originalForestPrivateOrder (R := S)) k p (reindex h)
    dsimp only at hCompat
    let recoverFrom (labels : Fin k → _) (i : Fin k) :=
      (NativeCCZRun.originalNodeSelectedOrderEquiv (labels i)).symm
        (NativeCCZRun.originalCCZForestDisclosedOrders st k p i)
    have hRecover : recover h = recoverFrom
        (NativeCCZRun.originalCCZForestHiddenLabels (R := S) split tracks st g r cap leaf initial' H k p (reindex h)) :=
      congrArg recoverFrom hVal.2.2
    have hGuard : S.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' H
        (originalForestPrivateOrder (R := S)) k p (reindex h) ↔
        (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) = recover h :=
      hCompat.trans ⟨fun he => hOrders.symm.trans (he.trans hRecover.symm), fun he => hOrders.trans (he.trans hRecover)⟩
    have hStopped := originalForestActualStopped_on_common R place (fun i g => target (i,g)) slots spec leaf initial code tape tapeLen
      (initialFamily (NativeCCZRun.originalCCZForestHiddenInitial (R := S) split tracks st g r cap leaf initial' H k p (reindex h)))
      fresh blank H base fallback j node p (reindex h)
    dsimp only at hStopped
    let commonAtHistory (b : H) (q : Clear R) := originalForestActualStoppedOn (R := S) spec state.member j node
      (originalForestActualFamily_on_common R place (fun i g => target (i,g)) slots spec leaf initial code tape tapeLen
        (initialFamily b) k p) state.prior state.operator q fresh state.retired blank leaf
    have hStop : realized (reindex h) = common h := hStopped.trans
      (congrArg₂ commonAtHistory hStartup.symm hVal.1.symm)
    have hWeight : localWeight' (reindex h) = localWeight h := hVal.2.1.symm
    by_cases hs : S.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' H
        (originalForestPrivateOrder (R := S)) k p (reindex h)
    · have hs' : (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) = recover h := hGuard.mp hs
      simp only [left,right,if_pos hs,if_pos hs',hWeight,hStop]
    · have hs' : (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) ≠ recover h := mt hGuard.mpr hs
      simp only [left,right,if_neg hs,if_neg hs']
  change (∑ h : Realized, left h) = ∑ h : Common, right h
  exact (Fintype.sum_equiv reindex right left (fun h => (hRow h).symm)).symm

end

end QSampVerif.HNTest.NativeMeasurement
