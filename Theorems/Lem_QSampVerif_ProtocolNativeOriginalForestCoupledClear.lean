import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestStartRow

set_option autoImplicit false
set_option maxHeartbeats 215000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ NativeCCZRun TrapCode Distillation CCZInjection CCZGlobalPreparationLayout FourOriginalClearFrontier FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev Columns (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Cuts (lam : ℕ) (C : TargetCircuit) := (fourPreparationJobIndices (Jobs lam C)).length*(fourTreeNodeOrder (D lam C)).length
private abbrev AfterFour (lam : ℕ) (C : TargetCircuit) :=
  FourOriginalRosterWords (D lam C) (originalRosterWidth (Jobs lam C) (V lam C)) (Cuts lam C) ×
    ((OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → Bool) × Unit)

variable {lam : ℕ} {C : TargetCircuit}

section Canonical

variable {ambient : ℕ}
variable (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
variable (π : Equiv.Perm (Positions (V lam C))) (columns : Columns lam C)
variable (fault : Roots R → Fin (14^D lam C) → Bool)

private abbrev codeRun := R.withSecrets π R.orders R.orderLength
private abbrev magic (v : ℕ) := authenticatedMagicColumn (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩)

/-- The normalized CCZ clear columns depend on the original graph CCZ
columns, the fixed root bitmap, and the private code. -/
def originalForestCoupledStartClear : Clear R :=
  fun j => Sum.elim ((codeRun R π).originalCCZForestStartGraphLeaf hJobs columns fault j) (fun _ => magic (V lam C))

/-- Canonical clear startup columns satisfy the initial forest invariant,
including labels at which every physical startup read is absent. -/
theorem originalForestCoupledStartClear_invariant :
    (codeRun R π).OriginalCCZForestClearInvariant fault 0 (originalForestCoupledStartClear R hJobs π columns fault) := by
  apply (codeRun R π).originalCCZForestClearInvariant_zero
  intro j l
  let T := codeRun R π
  let i := T.originalCCZForestStartJobIndex hJobs j
  let a := originalCCZRosterJobIndex (Jobs lam C) i
  let u := originalCCZClearPacketColumn (Jobs lam C)[a] (originalCCZRosterJobIndex_kind i) (V lam C) π
    (columns a (originalCCZRosterLeafIndex (D lam C) i l))
  change bornWeight (originalGraphCCZColumn_unit u (fault j l)) = 1 ∧
    (fault j l = false → originalGraphCCZColumn_unit u (fault j l) = magic (V lam C))
  by_cases h : fault j l = false
  · have hu : originalGraphCCZColumn_unit u (fault j l) = magic (V lam C) := if_pos (Or.inl h)
    exact ⟨(congrArg bornWeight hu).trans (authenticatedMagicColumn_weight _ _), fun _ => hu⟩
  · obtain ⟨_,_,ha,_,hi⟩ := originalGraphCCZColumn_normalize_unit u (fault j l) (fun hx => (h hx).elim)
    exact ⟨ha,hi⟩

end Canonical

variable {F G : ClassicalVerifier} {beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (hJobs : R.jobs = Jobs lam C)
variable (π : Equiv.Perm (Positions (V lam C))) (columns : Columns lam C)
variable (fault : Roots R → Fin (14^D lam C) → Bool)
variable {P : Prover} {order : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}
variable (row : OriginalGraphFourStartFactor (Vfy := F) (beforeCCZ := beforeCCZ) (prior := prior)
  (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots)
variable (reference : Str) (bits base sourceRounds : ℕ) (rowColumns : Columns lam C) (rowFault : Fault lam C) (weight : ℝ)
variable (outer : Matrix (Qubits P.n) (AfterFour lam C) ℂ)
variable (q : Path P (G.rounds (commonInput lam C)+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C))

private abbrev T := row.boundary.run
private abbrev rowIndex := R.originalCCZRootIndexEquiv (T row) (hJobs.trans row.boundary.jobs.symm)

/-- In a genuine original Four start, the recorded clear field and
fault bitmap are exactly the fields reconstructed from its graph row. -/
theorem OriginalGraphFourStartFactor.matches_clear
    (hm : row.matches reference bits base sourceRounds rowColumns rowFault weight outer q) :
    row.marked = (fun j => rowFault ((T row).originalCCZForestStartJobIndex row.boundary.jobs j)) ∧
    row.clear = originalForestCoupledStartClear (T row) row.boundary.jobs (T row).π rowColumns row.marked := by
  obtain ⟨keys,H,hPlace,hSeed,hPerm,hCode,hOrders,hTape,hPads,hMark,hClear,hWeight,hOuter⟩ := hm
  exact ⟨hMark,hClear⟩

/-- An actual accepted startup row has the canonical common clear
columns whenever the code, selected graph columns, and original leaf
bitmap agree. The verifier transcripts may differ across rows. -/
theorem OriginalGraphFourStartFactor.matches_clear_reindex
    (hm : row.matches reference bits base sourceRounds rowColumns rowFault weight outer q)
    (hCode : (T row).π = π)
    (hMarks : ∀ j l, fault j l = rowFault (R.originalCCZForestStartJobIndex hJobs j) l)
    (hColumns : ∀ i l, columns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l) =
      rowColumns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l)) :
    originalForestCoupledStartClear R hJobs π columns fault = row.clear ∘ rowIndex R hJobs row := by
  obtain ⟨hMarked,hClear⟩ := row.matches_clear reference bits base sourceRounds rowColumns rowFault weight outer q hm
  have hFlag (j : Roots R) (l : Fin (14^D lam C)) :
      fault j l = row.marked (rowIndex R hJobs row j) l := by
    rw [hMarked, hMarks j l]
    rfl
  have hRow (j : Roots R) (a : MagicSource (D lam C)) :
      originalForestCoupledStartClear R hJobs π columns fault j a = row.clear (rowIndex R hJobs row j) a := by
    have he := congrFun (congrFun hClear (rowIndex R hJobs row j)) a
    refine .trans ?_ he.symm
    cases a with
    | inl l =>
      exact originalForestStartGraphLeaf_eq_of_cczColumns (codeRun R π) ((T row).withSecrets (T row).π (T row).orders (T row).orderLength)
        hJobs row.boundary.jobs hCode.symm columns rowColumns fault row.marked j (rowIndex R hJobs row j) rfl l (hFlag j l)
        (fun i => hColumns i l)
    | inr n => rfl
  exact funext fun j => funext (hRow j)

end

end QSampVerif.HNTest.NativeMeasurement
