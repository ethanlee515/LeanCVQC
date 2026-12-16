import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestCommonTarget

set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 11000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- A change of private code or order tape keeps the terminal target
wire chart of the same admitted visible ledger. -/
theorem selectedPhysicalInput_eq_of_terminal_withSecrets
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (member : Roots R → CCZPublicMembers (D lam C))
    (π : Equiv.Perm (Positions (V lam C))) (order : List Bool) (hLength : order.length = R.roster.length)
    (L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x start gates reports split tracks lam C)
    (M : OriginalCCZPhysicalBoundaryFamily (R.withSecrets π order hLength) member R.nodes
      Vfy x start gates reports split tracks lam C)
    (hDepth : 0 < D lam C)
    (p q : R.originalCCZForestSlots lam C R.nodes member → Pad (Positions (V lam C)))
    (hPlace : (L.witness p).layout.place = (M.witness q).layout.place) :
    (L.witness p).layout.selectedPhysicalInput (L.witness p).run (L.witness p).jobs hDepth (L.witness p).seed =
      (M.witness q).layout.selectedPhysicalInput (M.witness q).run (M.witness q).jobs hDepth (M.witness q).seed := by
  let K : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x start gates reports split tracks lam C :=
    ⟨M.originalJobs,M.witness,M.fresh,M.selected,M.pad⟩
  exact selectedPhysicalInput_eq_of_terminal R member L K hDepth p q hPlace

/-- A terminal witness has consumed the same disclosed member for
each original node as the carried public ledger. -/
theorem terminalState_member
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (member : Roots R → CCZPublicMembers (D lam C))
    (L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x start gates reports split tracks lam C)
    (p : R.originalCCZForestSlots lam C R.nodes member → Pad (Positions (V lam C))) (j : Roots R) :
    member j = cczStateMembers (j.val*cczDistillationNodes (D lam C)) (L.witness p).seed.verifierState := by
  let W := L.witness p
  let hJobs := L.originalJobs.trans W.jobs.symm
  let k := R.originalCCZRootIndexEquiv W.run hJobs j
  have hClock : k.val*cczDistillationNodes (D lam C) = j.val*cczDistillationNodes (D lam C) := rfl
  funext n
  have hDone := (R.literalForestNodeEquiv (j,n)).isLt
  have hRank := R.literalForestNodeEquiv_of_jobs W.run hJobs j n
  have hUsed : (W.run.literalForestNodeEquiv (k,n)).val < R.nodes := hRank.symm ▸ hDone
  have hEq := (W.frontier.usedMembers k n hUsed).trans (L.selected p j n hDone)
  rw [hClock] at hEq
  exact hEq.symm

/-- The representative terminal witness determines the same selected
target input when viewed in the fixed original accepted layout. -/
theorem terminalSelectedPhysicalInput_eq_original
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (member : Roots R → CCZPublicMembers (D lam C))
    (L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x start gates reports split tracks lam C)
    (p : R.originalCCZForestSlots lam C R.nodes member → Pad (Positions (V lam C)))
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C)
    (hPlace : (L.witness p).layout.place = B.place) :
    (L.witness p).layout.selectedPhysicalInput (L.witness p).run (L.witness p).jobs hDepth (L.witness p).seed =
      B.selectedPhysicalInput R L.originalJobs hDepth (L.witness p).seed :=
  (L.witness p).layout.selectedPhysicalInput_eq_of_place B (L.witness p).run R (L.witness p).jobs L.originalJobs
    hDepth (L.witness p).seed (L.witness p).seed hPlace (L.witness p).roster hRoster (fun _ => rfl)

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
