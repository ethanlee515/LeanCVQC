import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPauliAverage
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRefinementAdmission

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 14600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
variable (j : Roots R) (node : CCZTreeNode (D lam C))

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev clock := start beforeCCZ lam C + rank R j node*Rounds
private abbrev nextClock := start beforeCCZ lam C + (rank R j node+1)*Rounds
private abbrev PadTable (m : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  R.originalCCZForestSlots lam C k m → Pad (Positions (V lam C))
private abbrev Family (m : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C

variable (L : Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R member (rank R j node))
variable (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)

/-- A genuine selected cell supplies its own next physical pad family,
its replay evidence, and the exact positive accepted suffix. The
private roster order word remains fixed across this replay. -/
theorem OriginalForestPositiveNodeCell.admittedStep
    (a : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds) (m : Pick)
    (cell : OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node L place orders slots a m)
    (hAdmit : cell.admitted R member j node L place orders slots)
    (hGeom : L.HasGeometry)
    (hTape : ∀ p, (L.witness p).run.orders = secrets (L.witness p).layout.tapes)
    (hFixedTape : ∀ p q, secrets (L.witness p).layout.tapes = secrets (L.witness q).layout.tapes) :
    let chosen := currentMember R member j node m
    let selected := selectedFamily R member j node L m
    ∃ T : Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R chosen (rank R j node+1),
      ReplaysNode R chosen j node selected T a ∧ T.HasGeometry ∧
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (T.witness p) (T.fresh p)) ∧
      (∀ p, (T.witness p).run.orders = secrets (T.witness p).layout.tapes) ∧
      (∀ p q, secrets (T.witness p).layout.tapes = secrets (T.witness q).layout.tapes) ∧
      ∀ p, let A := T.witness p
        cell.read p = nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
          (nextClock (beforeCCZ := beforeCCZ) R j node)
          (prior.rounds (commonInput lam C)-nextClock (beforeCCZ := beforeCCZ) R j node+(targetReadRounds lam C).length) A.prior := by
  intro chosen selected
  obtain ⟨T,replay,hData,hRead⟩ := cell.successor hAdmit
  let E := selectedPadEquiv R member j node lam C m
  have hSelected (p : PadTable R chosen (rank R j node)) : selected.witness p = L.witness (E.symm p) :=
    (congrArg selected.witness (E.apply_symm_apply p).symm).trans (selectedFamily_witness R member j node L m (E.symm p))
  have hG : selected.HasGeometry := fun p => by rw [hSelected]; exact hGeom _
  have hT (p : PadTable R chosen (rank R j node+1)) :
      ∃ q, (T.witness p).run = (L.witness q).run ∧ (T.witness p).layout = (L.witness q).layout := by
    obtain ⟨old,hRun,hLayout,_,_,_⟩ := replay p
    change (T.witness p).run = (selected.witness old).run at hRun
    change (T.witness p).layout = (selected.witness old).layout at hLayout
    rw [hSelected old] at hRun hLayout
    exact ⟨E.symm old,hRun,hLayout⟩
  refine ⟨T,replay,replay.hasGeometry hG,hData,?_,?_,hRead⟩
  · intro p
    obtain ⟨q,hr,hl⟩ := hT p
    rw [hr,hl]
    exact hTape q
  · intro p q
    obtain ⟨p',_,hp⟩ := hT p
    obtain ⟨q',_,hq⟩ := hT q
    rw [hp,hq]
    exact hFixedTape p' q'

end

end QSampVerif.HNTest.NativeMeasurement
