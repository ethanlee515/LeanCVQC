import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonTerminalData



set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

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

open OriginalForestTerminalData

/-- A fixed private key's terminal sum is the common strict history
sum with the original full recovered-control predicate. -/
theorem originalForestCoupledKeyTerminal_on_common (π : Code (V lam C)) (a : Control R) (s : Target lam C) (y : Output lam C) :
    originalForestCoupledKeyTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s p y =
      ∑ z : OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π,
        if a = originalForestTerminalRecover (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π z then
          terminalWeight (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial fallback H base weight p π z *
          (commonTerminalRead (beforeCCZ := beforeCCZ) R hJobs hLength other place slots spec leaf initial fresh blank fallback H base family p π a s z y).re
        else 0 := by
  let A := template R π
  let T := originalForestCoupledRun R hJobs hLength other π a s
  let I := templateStart R initial π
  let J := originalForestCoupledInitial R hJobs hLength other initial π a s
  let st := st (beforeCCZ := beforeCCZ) (lam := lam) (C := C)
  let cap := cap (Vfy := Vfy) (lam := lam) (C := C)
  let g := gates (lam := lam) (C := C)
  let r := reports (lam := lam) (C := C)
  let Common := OriginalForestTerminalHidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π
  let Realized := originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s R.nodes p
  letI : Fintype (H π) := hiddenFintype π
  letI : Fintype Realized := NativeCCZRun.instFintypeOriginalCCZForestHiddenPrefix (R := T) split tracks st g r cap leaf J π (H π) R.nodes p
  let E : Common ≃ Realized := A.originalCCZForestHiddenReindexOnOrders T.orders T.orderLength split tracks st g r cap leaf I (H π) R.nodes le_rfl p
  let state := terminalState (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial p
  let guard (z : Realized) := T.originalCCZForestHiddenCompatible split tracks st g r cap leaf J (H π)
    (originalForestPrivateOrder (R := T)) R.nodes p z
  let source (z : Realized) := originalForestCoupledSource (Vfy := Vfy) (split := split) (tracks := tracks)
    R hJobs hLength other leaf initial H π a s R.nodes p z
  let realized (z : Realized) := originalForestActualRead (R := T) spec leaf J (family π a s (source z)) fresh blank (H π) (base π) fallback R.nodes p z
  let actualWeight (z : Realized) := T.originalCCZForestHiddenWeight split tracks st g r cap leaf J (H π) (base π) (weight π) fallback R.nodes p z
  let recover (z : Common) := originalForestTerminalRecover (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial H p π z
  let left (z : Realized) := if guard z then actualWeight z * (realized z y).re else 0
  let right (z : Common) := if a = recover z then terminalWeight (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial fallback H base weight p π z *
    (commonTerminalRead (beforeCCZ := beforeCCZ) R hJobs hLength other place slots spec leaf initial fresh blank fallback H base family p π a s z y).re else 0
  have hOrders : (fun i : Fin R.nodes => originalForestPrivateOrder (R := T) i.val) = a := by
    funext i
    exact originalForestPrivateOrder_reassembled R hJobs hLength π a s other i
  have hRow (z : Common) : left (E z) = right z := by
    have hVal := A.originalCCZForestHiddenValues_withOrders T.orders T.orderLength split tracks st g r cap leaf I
      (H π) (base π) (weight π) fallback R.nodes le_rfl p z
    dsimp only at hVal
    have hStartup := A.originalCCZForestHiddenInitial_reindex T.orders T.orderLength split tracks st g r cap leaf I (H π) R.nodes le_rfl p z
    dsimp only at hStartup
    have hCompat := NativeCCZRun.originalCCZForestHiddenCompatible_iff (R := T) split tracks st g r cap leaf J
      (H π) (originalForestPrivateOrder (R := T)) R.nodes p (E z)
    dsimp only at hCompat
    let recoverFrom (labels : Fin R.nodes → Fin 14 → UseDecodedRecord) (i : Fin R.nodes) :=
      (originalNodeSelectedOrderEquiv (labels i)).symm (originalCCZForestDisclosedOrders st R.nodes p i)
    have hRecover : recover z = recoverFrom (T.originalCCZForestHiddenLabels split tracks st g r cap leaf J (H π) R.nodes p (E z)) :=
      congrArg recoverFrom hVal.2.2
    have hGuard : guard (E z) ↔ a = recover z :=
      hCompat.trans ⟨fun h => hOrders.symm.trans (h.trans hRecover.symm),fun h => hOrders.trans (h.trans hRecover)⟩
    have hRead := originalForestActualRead_on_common R place (fun i j => s (i,j)) slots spec leaf initial π T.orders T.orderLength
      (family π a s (source (E z))) fresh blank (H π) (base π) fallback R.nodes p (E z)
    dsimp only at hRead
    let atHistory (u : H π) (clear : Clear R) := originalForestActualReadOn (P := P) (R := T) R.nodes state.member
      (originalForestActualFamily_on_common R place (fun i j => s (i,j)) slots spec leaf initial π T.orders T.orderLength
        (family π a s u) R.nodes p) state.operator clear fresh state.retired blank
    have hCommon : realized (E z) = commonTerminalRead (beforeCCZ := beforeCCZ) R hJobs hLength other place slots spec leaf initial fresh blank fallback H base family p π a s z :=
      hRead.trans (congrArg₂ atHistory hStartup.symm hVal.1.symm)
    have hw : actualWeight (E z) = terminalWeight (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial fallback H base weight p π z := hVal.2.1.symm
    by_cases hs : guard (E z)
    · simp only [left,right,if_pos hs,if_pos (hGuard.mp hs),hw,hCommon]
    · simp only [left,right,if_neg hs,if_neg (mt hGuard.mpr hs)]
  have hLeft : originalForestCoupledKeyTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s p y =
      ∑ z : Realized, left z := by
    unfold originalForestCoupledKeyTerminal
    refine Finset.sum_congr (by ext z; simp) fun z _ => ?_
    change (if guard z then actualWeight z else 0) * (realized z y).re = left z
    simp only [left,ite_mul,zero_mul]
  exact hLeft.trans (Fintype.sum_equiv E right left (fun z => (hRow z).symm)).symm


end

end QSampVerif.HNTest.NativeMeasurement
