import Theorems.Lem_QSampVerif_ProtocolOriginalGraphFourRankedStart
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphOptionalCentered
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestCentered

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ TrapCode FourRosterReplay CCZInjection
open scoped Classical Matrix ComplexOrder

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
variable {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
  {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
  {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str} {slots : Slots lam C}

private abbrev Factor (order : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (split := split) (tracks := tracks) lam C P bank retained offset order slots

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

private abbrev Hidden (lam : ℕ) (C : TargetCircuit) := OriginalRankedGraphPhysicalHidden lam C
private abbrev Code (lam : ℕ) (C : TargetCircuit) := Equiv.Perm (Positions (V lam C))
private abbrev Vid (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) := OriginalGraphFourVisibleRow front lam C P
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev Cipher (lam : ℕ) (C : TargetCircuit) (P : Prover) := Matrix (Qubits P.n) ((Selected lam C → Bool) × Unit) ℂ

variable {context seed : Str → Str}
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context)
  (seed := seed) (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (background : OriginalRankedGraphCodeOrderBackground lam C)
variable {Q : Type} [Fintype Q]
variable (H : Code lam C → Type) [∀ π, Fintype (H π)]

private abbrev roster (h : Hidden lam C) := (originalRankedGraphPhysicalCodeOrderFiber lam C).symm (background,h)
private abbrev RowFactor (h : Hidden lam C) := Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots)
  (Order lam C offset (roster background h))

variable (starts : ∀ h : Hidden lam C, Q → Vid front lam C P → Option
  (RowFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split)
    (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) background h))
variable (tag : ∀ h : Hidden lam C, Q → H h.1)
variable (canonicalColumns : ∀ π, H π → Cols lam C)
variable (envelope : ∀ π, H π → ℝ) (mass : Hidden lam C → Q → ℝ)

/-- The weighted genuine original start for one visible Four row. -/
def originalRankedGraphVisibleRead (j : Vid front lam C P) (h : Hidden lam C) (q : Q) : Output lam C → ℂ :=
  (starts h q j).elim 0 (fun f => (f.weight : ℂ) • f.read spec.depth)

/-- Center one visible ranked Four record on the common incoming physical
reference, carrying its actual private startup weights. -/
def OriginalRankedGraphVisibleForestSpec (j : Vid front lam C P)
    (Ω : Matrix (Qubits (Pprep lam C).n) (Qubits (Pprep lam C).n) ℂ)
    (outer : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (M : ℕ) (h : ℝ) : Prop :=
  let x := commonInput lam C
  let y (o : Output lam C) := ((compiledTargetCircuit lam C).outputDist o : ℂ)
  Ω.PosSemidef →
  Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
  0 < C.outW.length →
  ∀ (rounds : Hidden lam C → ℕ) (observe : Hidden lam C → Observe lam C P)
    (columns : Hidden lam C → Q → Cols lam C) (fault : Hidden lam C → Fault lam C)
    (fourFault : Hidden lam C → FourFault lam C) (η : Hidden lam C → Q → Unit → ℂ)
    (G : Hidden lam C → Cipher lam C P)
    (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n),
  (∀ π, (∀ z, 0 ≤ envelope π z) ∧ ∑ z, envelope π z ≤ 1) →
  (∀ k q, 0 ≤ mass k q) →
  (∀ k z, (∑ q, if tag k q = z then mass k q else 0) ≤ envelope k.1 z) →
  (∀ k q i l, canonicalColumns k.1 (tag k q) (originalCCZRosterJobIndex (Jobs lam C) i)
    (originalCCZRosterLeafIndex (D lam C) i l) =
    columns k q (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l)) →
  (∀ k i, (Finset.univ.filter (fun l => fault k i l = true)).card < 2^D lam C) →
  (∀ k k', fault k = fault k') →
  (∀ k q F, starts k q j = some F → 0 ≤ F.weight ∧ F.weight ≤ mass k q ∧
    OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      lam C P bank retained offset (Tape lam C offset (roster background k)) slots
      (protocolCoinPrecision (protocolScale lam C.encode.length)) (physicalBase x).length (rounds k) (observe k)
      (columns k q) (fault k) (fourFault k) (η k q) (G k) j F) →
  (∀ k q F, starts k q j = some F →
    F.boundary.layout.place = place ∧ F.outer = outer ∧ F.startReference spec.depth = Ω) →
  (∀ k q F, starts k q j = some F → F.boundary.run.nodes+1 ≤ M) →
  acceptedL1 (centerAccepted y ((Fintype.card (Hidden lam C) : ℂ)⁻¹ • ∑ k, ∑ q, originalRankedGraphVisibleRead spec background starts j k q)) ≤
    2 * nativeFactorizableError 0 M (3^V lam C) h * refMass Ω outer

theorem originalRankedGraphVisibleRead_centered (j : Vid front lam C P)
    (Ω : Matrix (Qubits (Pprep lam C).n) (Qubits (Pprep lam C).n) ℂ)
    (outer : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (M : ℕ) (h : ℝ) :
    OriginalRankedGraphVisibleForestSpec (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase)
      (family := family) spec background H starts tag canonicalColumns envelope mass j Ω outer M h := by
  delta OriginalRankedGraphVisibleForestSpec
  intro x y hΩ hFinal hOut rounds observe columns fault fourFault η G place
    hEnvelope hMass hFineCap hColumns hCapped hFault hStarts hVisible hCount
  by_cases hLive : ∃ k q F, starts k q j = some F
  swap
  · have hZero (k : Hidden lam C) (q : Q) : originalRankedGraphVisibleRead spec background starts j k q = 0 := by
      cases hk : starts k q j with
      | none => simp only [originalRankedGraphVisibleRead,hk,Option.elim_none]
      | some F => exact (hLive ⟨k,q,F,hk⟩).elim
    simp only [hZero,Finset.sum_const_zero,smul_zero,map_zero,acceptedL1,Pi.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (nativeFactorizableError_nonneg 0 M (3^V lam C) h))
      ((RCLike.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same outer).trace_nonneg).1)
  obtain ⟨ki,qi,anchorCell,hAnchor⟩ := hLive
  let U := anchorCell.boundary.run
  let other := background.2.1
  let canonicalFault (i : Roots U) := fault ki (U.originalCCZForestStartJobIndex anchorCell.boundary.jobs i)
  let base (π : Code lam C) (z : H π) :=
    originalForestCoupledStartClear U anchorCell.boundary.jobs π (canonicalColumns π z) canonicalFault
  let EqKey := originalRankedGraphForestMeanEquiv U anchorCell.boundary.jobs
  let use (π : Code lam C) (a : Fin U.nodes → Fin 14 → Fin 3 → Bool) (s : (TargetCCZIndex lam C × Fin 3) → Bool) :=
    EqKey.symm (s,π,a)
  let Key := (Fin U.nodes → Fin 14 → Fin 3 → Bool) × ((TargetCCZIndex lam C × Fin 3) → Bool)
  let useLabel (π : Code lam C) (k : Key) (w : Q) : H π := tag (use π k.1 k.2) w
  have built (π : Code lam C) (k : Key) (w : Q) (F) (hF : starts (use π k.1 k.2) w j = some F) :
      ∃ B : OriginalForestCoupledPhysicalStart anchorCell other π k.1 k.2 (base π (useLabel π k w)),
        B.factor.weight = F.weight ∧ ∀ hd, B.factor.read hd = F.read hd := by
    let h := use π k.1 k.2
    have hHere := hVisible h w F hF
    have hAnchorHere := hVisible ki qi anchorCell hAnchor
    have hPlace := hAnchorHere.1.trans hHere.1.symm
    have hOuter := hHere.2.1.trans hAnchorHere.2.1.symm
    have hCanonicalFault (i : Fin (cczRootJobIndices U.jobs).length) (l : Fin (14^D lam C)) :
        canonicalFault i l = fault h (U.originalCCZForestStartJobIndex anchorCell.boundary.jobs i) l :=
      congrFun (congrFun (hFault ki h) (U.originalCCZForestStartJobIndex anchorCell.boundary.jobs i)) l
    have got := originalGraphFourRankedStart_of_visibleWitness (S := S) (b := b) (front := front) (suffix := suffix)
      (physicalBase := physicalBase) (family := family) anchorCell (roster background h) (canonicalColumns π (useLabel π k w)) canonicalFault
      F (protocolCoinPrecision (protocolScale lam C.encode.length)) (physicalBase x).length (rounds h) (observe h) (columns h w)
      (fault h) (fourFault h) (η h w) (G h) j (hStarts h w F hF).2.2 hPlace hOuter hCanonicalFault (hColumns h w)
    have hFields : originalRankedGraphPhysicalCodeOrderFiber lam C (roster background h) = (background,h) :=
      Equiv.apply_symm_apply _ _
    let atFields (fields : OriginalRankedGraphCodeOrderBackground lam C × Hidden lam C) : Prop :=
      ∃ A : OriginalForestCoupledPhysicalStart anchorCell fields.1.2.1 fields.2.1
          ((U.originalCCZForestChronologicalOrders anchorCell.boundary.jobs) fields.2.2.1) fields.2.2.2
          (originalForestCoupledStartClear U anchorCell.boundary.jobs fields.2.1
            (canonicalColumns π (useLabel π k w)) canonicalFault),
        A.factor.weight = F.weight ∧ ∀ hd, A.factor.read hd = F.read hd
    have hInstalled : atFields (background,h) := Eq.mp (congrArg atFields hFields) got
    let chronological := U.originalCCZForestChronologicalOrders anchorCell.boundary.jobs
    let atControl (a : Fin U.nodes → Fin 14 → Fin 3 → Bool) : Prop :=
      ∃ B : OriginalForestCoupledPhysicalStart anchorCell other π a k.2 (base π (useLabel π k w)),
        B.factor.weight = F.weight ∧ ∀ hd, B.factor.read hd = F.read hd
    have hControl : chronological h.2.1 = k.1 := chronological.apply_symm_apply k.1
    exact Eq.mp (congrArg atControl hControl) hInstalled
  let optional (π : Code lam C) (k : Key) (w : Q) : Option
      (OriginalForestCoupledPhysicalStart anchorCell other π k.1 k.2 (base π (useLabel π k w))) :=
    (starts (use π k.1 k.2) w j).attach.map (fun f => (built π k w f.val f.property).choose)
  have hOptionalNone (π : Code lam C) (k : Key) (w : Q) (hr : starts (use π k.1 k.2) w j = none) :
      optional π k w = none := by
    have ha := Option.attach_eq_none_iff.mpr hr
    simp only [optional,ha,Option.map_none]
  have hOptionalSome (π : Code lam C) (k : Key) (w : Q) (F) (hr : starts (use π k.1 k.2) w j = some F) :
      optional π k w = some (built π k w F hr).choose := by
    simp only [optional,Option.attach_eq_some _ ⟨F,hr⟩,Option.map_some]
  have hWeight (π : Code lam C) (k : Key) (w : Q) (f) (hf : optional π k w = some f) :
      0 ≤ f.factor.weight ∧ f.factor.weight ≤ mass (use π k.1 k.2) w := by
    cases hr : starts (use π k.1 k.2) w j with
    | none =>
      rw [hOptionalNone π k w hr] at hf
      contradiction
    | some F =>
      have hh : (built π k w F hr).choose = f :=
        Option.some.inj ((hOptionalSome π k w F hr).symm.trans hf)
      rw [← hh,(built π k w F hr).choose_spec.1]
      exact ⟨(hStarts _ _ F hr).1,(hStarts _ _ F hr).2.1⟩
  have hReadAt (s : (TargetCCZIndex lam C × Fin 3) → Bool) (π : Code lam C)
      (a : Fin U.nodes → Fin 14 → Fin 3 → Bool) (w : Q) (o : Output lam C) :
      originalRankedGraphVisibleRead spec background starts j (use π a s) w o =
        (optional π (a,s) w).elim 0 (fun f => (f.factor.weight : ℂ) * f.factor.read spec.depth o) := by
    cases hr : starts (use π a s) w j with
    | none =>
      simp only [originalRankedGraphVisibleRead,hr,hOptionalNone π (a,s) w hr,Option.elim_none,Pi.zero_apply]
    | some F =>
      simp only [originalRankedGraphVisibleRead,hr,hOptionalSome π (a,s) w F hr,
        Option.elim_some,Pi.smul_apply,smul_eq_mul]
      rw [(built π (a,s) w F hr).choose_spec.1,(built π (a,s) w F hr).choose_spec.2 spec.depth]
  let fallback : RegisterBasis (V lam C) 3 → ℂ := authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)
  have hfallback : nativePlainMass fallback = 1 := authenticatedMagicColumn_weight _ _
  have hNonempty : 0 < (targetReadRounds lam C).length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
    omega
  have hLeaf (i : Roots U) : (Finset.univ.filter (fun l => canonicalFault i l = true)).card < 2^D lam C :=
    hCapped ki (U.originalCCZForestStartJobIndex anchorCell.boundary.jobs i)
  let zero : Pad (Positions (V lam C)) := ⟨0,0⟩
  let aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C))) :=
    fun _ => ⟨fun _ => zero,fun _ => ⟨fun _ => zero,fun _ => zero,fun _ => zero,fun _ => zero⟩⟩
  have hCentered := originalRankedGraphOptionalRead_centered anchorCell other spec canonicalFault fallback H base useLabel
    optional envelope (fun π k w => mass (use π k.1 k.2) w) (originalRankedGraphVisibleRead spec background starts j) M h
  have hResult := hCentered hReadAt hFinal hNonempty hEnvelope (fun π k w => hMass _ w) hWeight
    (fun π k z => hFineCap (use π k.1 k.2) z)
    (fun π z => originalForestCoupledStartClear_invariant U anchorCell.boundary.jobs π (canonicalColumns π z) canonicalFault)
    hfallback hLeaf aux (hCount ki qi anchorCell hAnchor)
  have hFinish := hVisible ki qi anchorCell hAnchor
  rw [hFinish.2.1,hFinish.2.2] at hResult
  exact hResult

end

end QSampVerif.HNTest.NativeMeasurement
