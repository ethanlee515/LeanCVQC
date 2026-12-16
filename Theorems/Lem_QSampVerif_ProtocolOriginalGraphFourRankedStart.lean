import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStarts
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledClear
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphForestCoins
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphFourVisibleRows

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ TrapCode FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) → (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev AfterFour (lam : ℕ) (C : TargetCircuit) :=
  FourOriginalRosterWords (D lam C) (originalRosterWidth (Jobs lam C) (V lam C))
    ((fourPreparationJobIndices (Jobs lam C)).length*(fourTreeNodeOrder (D lam C)).length) ×
    ((OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → Bool) × Unit)

variable {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
  {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
  {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str} {slots : Slots lam C}

private abbrev Factor (order : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (split := split) (tracks := tracks) lam C P bank retained offset order slots

private theorem flatPermutation_injective {v : ℕ} :
    Function.Injective (flatTrapPermutation (v := v)) := by
  let E : Positions v ≃ Fin (3*7^v) := finProdFinEquiv
  intro a b h
  apply Equiv.ext
  intro x
  apply E.injective
  have hh := DFunLike.congr_fun h (E x)
  simpa only [flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply,E] using hh

/-- Reindex a genuine Four row on the private code and chronological order
decoded from its original ranked tape. Its weight and reader are preserved. -/
def OriginalGraphFourRankedStartSpec
    {anchorOrder : TargetCCZIndex lam C → Fin 3 → Bool}
    (anchor : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) anchorOrder)
    (roster : OriginalRankedGraphCoins lam C)
    (columns : Cols lam C) (fault : Roots anchor.boundary.run → Fin (14^D lam C) → Bool) : Prop :=
  let x := commonInput lam C
  let first := (offset x).length
  let tape := protocolNativePristineRankedRosterTape lam C first roster
  let fields := originalRankedGraphPhysicalCodeOrderFiber lam C roster
  let code := fields.2.1
  let other := fields.1.2.1
  let target := fields.2.2.2
  let control := (anchor.boundary.run.originalCCZForestChronologicalOrders anchor.boundary.jobs) fields.2.2.1
  let normalized := originalForestCoupledStartClear anchor.boundary.run anchor.boundary.jobs code columns fault
  ∀ {order : TargetCCZIndex lam C → Fin 3 → Bool}
    (F : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) order)
    (bits base sourceRounds : ℕ) (FColumns : Cols lam C) (FFault : Fault lam C) (weight : ℝ)
    (G : Matrix (Qubits P.n) (AfterFour lam C) ℂ)
    (q : Path P (front.rounds x+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C)),
    F.matches (front := front) tape bits base sourceRounds FColumns FFault weight G q →
    order = (fun i g => target (i,g)) →
    anchor.boundary.layout.place = F.boundary.layout.place → F.outer = anchor.outer →
    (∀ j l, fault j l = FFault (anchor.boundary.run.originalCCZForestStartJobIndex anchor.boundary.jobs j) l) →
    (∀ i l, columns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l) =
      FColumns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l)) →
    ∃ A : OriginalForestCoupledPhysicalStart anchor other code control target normalized,
      A.factor.weight = F.weight ∧ ∀ hd, A.factor.read hd = F.read hd

theorem originalGraphFourRankedStart
    {anchorOrder : TargetCCZIndex lam C → Fin 3 → Bool}
    (anchor : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) anchorOrder)
    (roster : OriginalRankedGraphCoins lam C)
    (columns : Cols lam C) (fault : Roots anchor.boundary.run → Fin (14^D lam C) → Bool) :
    OriginalGraphFourRankedStartSpec (front := front) anchor roster columns fault := by
  delta OriginalGraphFourRankedStartSpec
  intro x first tape fields code other target control normalized order F bits base sourceRounds FColumns FFault weight G q
    hMatches hOrder hPlace hOuter hFault hColumns
  subst order
  have hPristine := originalRankedGraphPhysicalCodeOrderFiber_pristine lam C first roster
  have info := hMatches.choose_spec.choose_spec
  have hCode : F.boundary.run.π = code :=
    flatPermutation_injective (info.2.2.2.1.trans hPristine.1)
  have hTape : F.boundary.run.orders = protocolDistillationOrderTable lam C first tape := info.2.2.2.2.1
  have hOrders : F.boundary.run.orders = originalForestCommonOrderWord anchor.boundary.run anchor.boundary.jobs target other control :=
    hTape.trans (originalRankedGraphForest_orderTable anchor.boundary.run anchor.boundary.jobs first roster)
  have hClear := OriginalGraphFourStartFactor.matches_clear_reindex anchor.boundary.run anchor.boundary.jobs
    code columns fault F tape bits base sourceRounds FColumns FFault weight G q hMatches hCode hFault hColumns
  let actual := F.actualFamily (front := front) tape bits base sourceRounds FColumns FFault weight G q hMatches
  exact ⟨⟨F,actual,rfl,hPlace,hOuter,hCode,hOrders,hClear⟩,rfl,fun _ => rfl⟩

private abbrev Selected (lam : ℕ) (C : TargetCircuit) := OriginalRecordedSelectedRows lam C
private abbrev FourFault (lam : ℕ) (C : TargetCircuit) :=
  Fin (fourPreparationJobIndices (Jobs lam C)).length → Fin (4^D lam C) → Bool
private abbrev Observe (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  (Selected lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
    (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)
private abbrev Tape (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (roster : OriginalRankedGraphCoins lam C) :=
  protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster
private abbrev Order (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (roster : OriginalRankedGraphCoins lam C)
    (i : TargetCCZIndex lam C) :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
    (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length (Tape lam C offset roster))

variable {S : QFHEScheme} {b : ℕ} {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}

/-- Install the actual admitted visible Four row directly on the common
chronological forest, using the code and order read from its ranked tape. -/
def OriginalGraphFourRankedWitnessStartSpec
    {anchorOrder : TargetCCZIndex lam C → Fin 3 → Bool}
    (anchor : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) anchorOrder)
    (roster : OriginalRankedGraphCoins lam C)
    (columns : Cols lam C) (fault : Roots anchor.boundary.run → Fin (14^D lam C) → Bool) : Prop :=
  let fields := originalRankedGraphPhysicalCodeOrderFiber lam C roster
  let code := fields.2.1
  let target := fields.2.2.2
  let control := (anchor.boundary.run.originalCCZForestChronologicalOrders anchor.boundary.jobs) fields.2.2.1
  let normalized := originalForestCoupledStartClear anchor.boundary.run anchor.boundary.jobs code columns fault
  ∀ (F : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots)
      (Order lam C offset roster))
    (bits base rounds : ℕ) (observe : Observe lam C P) (FColumns : Cols lam C) (FFault : Fault lam C)
    (FGraphFour : FourFault lam C) (η : Unit → ℂ) (G : Matrix (Qubits P.n) ((Selected lam C → Bool) × Unit) ℂ)
    (row : OriginalGraphFourVisibleRow front lam C P),
  OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase) (family := family)
    lam C P bank retained offset (Tape lam C offset roster) slots bits base rounds observe FColumns FFault FGraphFour η G row F →
  anchor.boundary.layout.place = F.boundary.layout.place → F.outer = anchor.outer →
  (∀ j l, fault j l = FFault (anchor.boundary.run.originalCCZForestStartJobIndex anchor.boundary.jobs j) l) →
  (∀ i l, columns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l) =
    FColumns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l)) →
  ∃ A : OriginalForestCoupledPhysicalStart anchor fields.1.2.1 code control target normalized,
    A.factor.weight = F.weight ∧ ∀ hd, A.factor.read hd = F.read hd

theorem originalGraphFourRankedStart_of_visibleWitness
    {anchorOrder : TargetCCZIndex lam C → Fin 3 → Bool}
    (anchor : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) anchorOrder)
    (roster : OriginalRankedGraphCoins lam C)
    (columns : Cols lam C) (fault : Roots anchor.boundary.run → Fin (14^D lam C) → Bool) :
    OriginalGraphFourRankedWitnessStartSpec (S := S) (b := b) (front := front) (suffix := suffix)
      (physicalBase := physicalBase) (family := family) anchor roster columns fault := by
  delta OriginalGraphFourRankedWitnessStartSpec
  intro fields code target control normalized F bits base rounds observe FColumns FFault FGraphFour η G row
    hWitness hPlace hOuter hFault hColumns
  unfold OriginalGraphFourVisibleWitness at hWitness
  obtain ⟨css,s,clear,w,pub,coeff,hLiteral,hBad,hMatch⟩ := hWitness
  have hOrder : Order lam C offset roster = fun i g => target (i,g) :=
    funext fun i => funext fun g => (originalRankedGraphPhysicalCodeOrderFiber_pristine lam C (offset (commonInput lam C)).length roster).2.2 i g
  exact originalGraphFourRankedStart (front := front) anchor roster columns fault F bits base rounds
    FColumns FFault (‖η ()‖^2 * coeff) _ row.2.2.2 hMatch hOrder hPlace hOuter hFault hColumns

end

end QSampVerif.HNTest.NativeMeasurement
