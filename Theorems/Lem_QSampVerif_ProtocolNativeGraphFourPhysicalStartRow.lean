import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonStart
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetData
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourHandoff

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev InitialBoundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (lam : ℕ) (C : TargetCircuit) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks

private theorem decoratedCipher_eq_of_fourData
    {v d bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v d ambient lam C)
    (F : FourRosterReplay v d bits base ambient sourceRounds gates reports π (Jobs lam C) tapes keys)
    (h : B.MatchesFourData bits base sourceRounds π tapes keys)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : ∀ j : Fin (Jobs lam C).length,
      Fin ((Jobs lam C)[j].realCopies d) → (Fin ((Jobs lam C)[j].resourceRows v) → ZMod 2) → ℂ) :
    let R := B.fourReplay gates reports slots
    R.originalRosterAfterFourCCZDecoratedCipher (originalRosterGraphPaddedColumns R.originalRosterSelectedGraphPadTable columns) =
    F.originalRosterAfterFourCCZDecoratedCipher (originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns) := by
  have hEq := B.eq_of_matchesFourData F h
  subst B
  rfl

/-- The genuine decorated Four ciphertext of a physical start row is
an exact multiple of the normalized original CCZ forest input. The
normalization uses the common run and the actual whole-forest pad word. -/
def ProtocolNativeGraphFourPhysicalStartRowSpec
    {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    (prior : ClassicalVerifier) (bank retained offset : Str → Str) {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam bits base sourceRounds : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^V lam C))} {tapes keys : List Str}
    (A : InitialBoundary Vfy beforeCCZ Pprep split tracks lam C)
    (L : OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy (commonInput lam C) (beforeCCZ.rounds (commonInput lam C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C)
    (p : A.run.originalCCZForestSlots lam C 0 A.member → Pad (Positions (V lam C)))
    (F : FourRosterReplay (V lam C) (D lam C) bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (Jobs lam C) tapes keys)
    (hDepth : 0 < D lam C) (slots : Slots lam C)
    (columns : Cols lam C) (fault : Roots A.run → Fin (14^D lam C) → Bool)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) : Prop :=
    let R := A.run
    let W := L.witness p
    let fresh := targetOriginalFreshPacketPlacement A.layout R A.jobs A.roster hDepth A.seed
    let geom := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
    let chart := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 A.member)
    let blank : QState (Pprep lam C).n := fun z => if (ambientPacketBasis chart z).2 = (fun _ => false) then 1 else 0
    let actual := F.originalRosterAfterFourCCZDecoratedCipher
      (originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns)
    let weight := R.originalCCZForestStartGraphWeight A.jobs columns
    let leaf := R.originalCCZForestStartGraphLeaf A.jobs columns fault
    let clear (j : Roots R) := Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    R.SuffixGeometryEq W.run →
    ProtocolOriginalForestTargetData prior bank retained offset A.layout.place order slots W (L.fresh p) →
    W.layout.MatchesFourData bits base sourceRounds π tapes keys →
    (∀ j l, fault j l = false →
      let i := R.originalCCZForestStartJobIndex A.jobs j
      let a := originalCCZRosterJobIndex (Jobs lam C) i
      ∃ c : ℂ, columns a (originalCCZRosterLeafIndex (D lam C) i l) = c •
        (Jobs lam C)[a].plainResourceColumn (V lam C) (F.originalJobSecret a) π) →
    R.OriginalCCZForestClearInvariant fault 0 clear ∧ 0 ≤ weight ∧
    ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits (Pprep lam C).n) ℂ),
      amplitudeDensity (G *ᵥ actual) =
        weight • amplitudeDensity (G *ᵥ R.originalCCZForestPureKet W.layout A.jobs 0 A.member
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear
          (occupiedPadValue p) order fresh (fun _ _ => 1) blank)

/-- The startup boundary enters the native CCZ fold with the exact
normalized ciphertext on its physical pad word. -/
theorem protocolNativeGraphFour_physicalStartRow
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {offset context seed bank retained : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam bits base sourceRounds : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^V lam C))} {tapes keys : List Str}
    (A : InitialBoundary Vfy beforeCCZ Pprep split tracks lam C)
    (L : OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy (commonInput lam C) (beforeCCZ.rounds (commonInput lam C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C)
    (p : A.run.originalCCZForestSlots lam C 0 A.member → Pad (Positions (V lam C)))
    (F : FourRosterReplay (V lam C) (D lam C) bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (Jobs lam C) tapes keys)
    (hSeed : TargetInitialFromViewSpec context seed) (hDepth : 0 < D lam C) (slots : Slots lam C)
    (columns : Cols lam C) (fault : Roots A.run → Fin (14^D lam C) → Bool)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) :
    ProtocolNativeGraphFourPhysicalStartRowSpec prior bank retained offset A L p F hDepth slots columns fault order := by
  delta ProtocolNativeGraphFourPhysicalStartRowSpec
  intro R W fresh geom chart blank actual weight leaf clear hGeometry hData hRecord hClean
  let T := W.run
  let e := R.originalCCZRootIndexEquiv T (A.jobs.trans W.jobs.symm)
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let replay := W.layout.fourReplay g r slots
  have hLayout := W.layout.eq_of_matchesFourData F hRecord
  have hSameCode : W.layout.perm = π := hRecord.2.2.2.1
  have hSecret (a : Fin (Jobs lam C).length) : replay.originalJobSecret a = F.originalJobSecret a := by
    change (W.layout.fourReplay g r slots).originalJobSecret a = _
    rw [hLayout]
    rfl
  have hCleanW (j : Roots T) (l : Fin (14^D lam C)) (h : fault (e.symm j) l = false) :
      let i := T.originalCCZForestStartJobIndex W.jobs j
      let a := originalCCZRosterJobIndex (Jobs lam C) i
      ∃ c : ℂ, columns a (originalCCZRosterLeafIndex (D lam C) i l) = c •
        (Jobs lam C)[a].plainResourceColumn (V lam C) (replay.originalJobSecret a) W.layout.perm := by
    intro i a
    have hIndex : R.originalCCZForestStartJobIndex A.jobs (e.symm j) = i := Fin.ext rfl
    rw [hSecret,hSameCode]
    let ideal (k : Fin (cczRootJobIndices (Jobs lam C)).length) :=
      let b := originalCCZRosterJobIndex (Jobs lam C) k
      ∃ c : ℂ, columns b (originalCCZRosterLeafIndex (D lam C) k l) = c •
        (Jobs lam C)[b].plainResourceColumn (V lam C) (F.originalJobSecret b) π
    have hIdeal := hClean (e.symm j) l h
    exact Eq.mp (congrArg ideal hIndex) hIdeal
  obtain ⟨hInv,hWeight,hDyad⟩ := protocolOriginalForestStartRow_common A L p hSeed hDepth slots columns fault order
    (hGeometry.on 0) hData.place_eq hData.view.perm hData.layout_orders hData.fresh_eq hCleanW
  have hCipher := decoratedCipher_eq_of_fourData W.layout F hRecord slots columns
  refine ⟨hInv,hWeight,fun n G => ?_⟩
  exact (congrArg (fun ψ => amplitudeDensity (G *ᵥ ψ)) hCipher.symm).trans (hDyad n G)

end

end QSampVerif.HNTest.NativeMeasurement
