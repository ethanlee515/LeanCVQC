import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPhysicalFamily
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourAdmittedPadStarts
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetData
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestAllStartPads
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZSharedGeometry
import Theorems.Lem_QSampVerif_ProtocolCCZPublicCommands
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPrivatePermutation protocolPreparationRunTapes protocolCCZRecordedKeys

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : FourJobs (Jobs lam C), Fin (4^D lam C) → Key (originalRosterWidth (Jobs lam C) (V lam C) j)
private abbrev CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool

private theorem originalRosterSamePlacement
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys₁ keys₂ : List Str}
    (P : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys₁)
    (Q : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys₂) :
    P.originalWirePlacement = Q.originalWirePlacement :=
  preparationRosterWirePlacement_eq_of_publicSelection v d base ambient jobs bits sourceRounds bits sourceRounds
    π π tapes keys₁ tapes keys₂ P.rows Q.rows P.fits Q.fits P.keyCount Q.keyCount (fun _ => rfl)

private abbrev InitialBoundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (lam : ℕ) (C : TargetCircuit) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks

private theorem physicalStart_geometry
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam bits base sourceRounds : ℕ} {C : TargetCircuit} {bank retained : Str → Str} {keys keys₀ tapes : List Str}
    {π : Equiv.Perm (Fin (3*7^V lam C))}
    (A W : InitialBoundary Vfy beforeCCZ Pprep split tracks lam C)
    (F : FourRosterReplay (V lam C) (D lam C) bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (Jobs lam C) tapes keys)
    (F₀ : FourRosterReplay (V lam C) (D lam C) bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (Jobs lam C) tapes keys₀)
    {tape reference : Str} {first : ℕ} {original : Transcript} {c : CCZ lam C} {root : TargetOriginalFourRootPads (V lam C) lam C}
    (m : ProtocolNativeGraphFourAdmittedBoundary (prior := prior) W bank retained tape reference first original
      F.targetAcceptedLayout π (FourRosterReplay.secrets tapes) F.slots c root)
    (hPlaceA : A.layout.place = F₀.originalWirePlacement)
    (hPermA : A.layout.perm = flatTrapPermutation A.run.π)
    (hCodeA : flatTrapPermutation A.run.π = π) (hOrdersA : A.run.orders = FourRosterReplay.secrets tapes)
    (hClock : prior.rounds (commonInput lam C) =
      beforeCCZ.rounds (commonInput lam C)+protocolCCZDistillationRounds lam C) :
    A.run.SuffixGeometryEq W.run ∧ W.layout.place = A.layout.place ∧
      beforeCCZ.rounds (commonInput lam C)+W.run.horizon = prior.rounds (commonInput lam C) ∧
      ProtocolOriginalForestTargetView prior bank retained W := by
  have hLayout := m.layout_eq
  have hLayoutPlace := congrArg
    (fun B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C => B.place) hLayout
  have hOwnPlace : W.layout.place = F.originalWirePlacement := hLayoutPlace
  have hPlace : W.layout.place = A.layout.place := hOwnPlace.trans ((originalRosterSamePlacement F F₀).trans hPlaceA.symm)
  have hOrders : A.run.orders = W.run.orders := hOrdersA.trans m.orders_eq.symm
  have hLayoutPerm := congrArg
    (fun B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C => B.perm) hLayout
  have hPerm : W.layout.perm = flatTrapPermutation W.run.π := hLayoutPerm.trans m.permutation_eq.symm
  have hCommonPerm : A.layout.perm = W.layout.perm := hPermA.trans (hCodeA.trans (m.permutation_eq.symm.trans hPerm.symm))
  have hGeom := A.layout.originalCCZSuffixGeometry_eq W.layout A.run W.run A.jobs W.jobs
    hPermA hPerm A.roster W.roster hPlace.symm hCommonPerm hOrders
  have hEnd : beforeCCZ.rounds (commonInput lam C)+W.run.horizon = prior.rounds (commonInput lam C) :=
    (congrArg (beforeCCZ.rounds (commonInput lam C)+·) m.horizon_eq).trans hClock.symm
  exact ⟨hGeom,hPlace,hEnd,hPerm,hEnd.le,m.read⟩

/-- The original physical CCZ start covers every unopened CCZ and
retained Four root pad with the same geometry and the actual replay data. -/
def ProtocolNativeGraphFourPhysicalStartSpec
    (S : QFHEScheme) (b : ℕ) (front beforeCCZ prior Vfy : ClassicalVerifier) {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase bank retained : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C) : Prop :=
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let jobs := Jobs lam C
    let v := V lam C
    let d := D lam C
    let N := Cuts jobs d
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let deco := start+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let last := beforeCCZ.rounds x
    let first := (offset x).length
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let book := fourOriginalRosterKeyEquiv d width pattern
    let tapes := protocolPreparationRunTapes lam C first reference
    let π := protocolPrivatePermutation lam C first reference
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C first reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let targetOrder (i : TargetCCZIndex lam C) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C first reference)
    prior.rounds x = last+protocolCCZDistillationRounds lam C →
    (∀ tape (q : Transcript), q.length < prior.rounds x → Vfy.next (Vfy.view x tape q) = prior.next (prior.view x tape q)) →
    ∀ (css : ∀ i : FourJobs jobs, AddSubgroup (Word (width i)))
      (_hCSS : ∀ (i : FourJobs jobs) (y : Fin 3 → Word (width i)),
        let j := originalRosterJobIndex jobs i
        preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
          (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y)
      (columns : Cols lam C) (fault : Fault lam C)
      (_hClean : ∀ i l, fault i l = false →
        let j := originalCCZRosterJobIndex jobs i
        ∃ s : ℂ, columns j (originalCCZRosterLeafIndex d i l) = s •
          jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π)
      (disclosure : Str) (a : Path P cut 1) (raw : Path P start N) (q : Path P deco count)
      (measured : CCZ lam C → ∀ j : FourJobs jobs, Fin (fourTreeNodeOrder d).length → Key (3*width j)),
      let referencePast (c : CCZ lam C) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2
      let accepts (c : CCZ lam C) := (originalRosterReadPath (v := v) (d := d) (jobs := jobs) P
        (pub c) start (beforeCCZ.msgBound x) (referencePast c) raw css).passes 0 N
          (fourOriginalRosterMeasuredEquiv width (measured c))
      let origin (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) := w c (book.symm (root,measured c))
      let next (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) (tr : Transcript) :=
        (Vfy.next (Vfy.view x (origin c root).1 tr)).take (Vfy.msgBound x)
      let preDecoration (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
        let seed := origin c root
        let disclosed := adaptiveResourceHistory P (next c root) cut 1 a seed.2
        adaptiveResourceHistory P (pub c) start N raw disclosed
      let original (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
        adaptiveResourceHistory P (next c root) deco count q (preDecoration c root)
      let record (key : CCZ lam C × TargetOriginalFourRootPads v lam C)
          (B : TargetAcceptedLayout v d (Pprep lam C).n lam C) :=
        let source := origin key.1 key.2
        B.MatchesFourData bits (physicalBase x).length sourceRounds π tapes
          (protocolCCZRecordedKeys S Vfy lam C first source.1 source.2 setup) ∧
        adaptivePathKraus P (next key.1 key.2) deco count q (preDecoration key.1 key.2) =
          adaptivePathKraus P ((B.fourReplay g r hSlots).originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count q []
      (∀ c, accepts c) →
      ∃ (A : OriginalCCZBoundaryRealization v d (Pprep lam C).n lam C Vfy x last g r 0 split tracks)
        (L : OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy x last g r split tracks lam C),
        (∃ (keys : List Str) (F : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds
            g r π jobs tapes keys),
          A.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes keys ∧
          A.layout.place = F.originalWirePlacement) ∧
        A.seed = NativeCCZKeyState.initial (Pprep lam C).n A.run.nodes ∧
        A.layout.perm = flatTrapPermutation A.run.π ∧ flatTrapPermutation A.run.π = π ∧
        A.run.orders = FourRosterReplay.secrets tapes ∧ A.tape.drop first = reference.drop first ∧
        (∀ p, A.run.SuffixGeometryEq (L.witness p).run) ∧
        (∀ p, (L.witness p).run.orders = A.run.orders ∧
          (L.witness p).run.orders = FourRosterReplay.secrets (L.witness p).layout.tapes) ∧
        ∀ p,
          let key := originalGraphFourStartPadWord A.run A.jobs A.member p
          let W := L.witness p
          W.tape = (origin key.1 key.2).1 ∧ W.prior = original key.1 key.2 ∧
          W.tape.drop first = reference.drop first ∧
          ProtocolOriginalForestTargetData prior bank retained offset A.layout.place targetOrder hSlots W (L.fresh p) ∧
          record key W.layout ∧ (beforeCCZ.output (beforeCCZ.view x W.tape W.prior)).isSome = true

/-- A passing strict original Four row supplies the entire physical
pad family for the original CCZ fold. -/
theorem protocolNativeGraphFour_physicalStart
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase bank retained : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (hStarts : ProtocolNativeGraphFourAdmittedPadStarts (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) bank retained split tracks lam C P reference)
    (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str)
    (hSelected : ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C) :
    ProtocolNativeGraphFourPhysicalStartSpec S b front beforeCCZ prior Vfy (Pprep := Pprep) (suffix := suffix)
      (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained) (family := family)
      (split := split) (tracks := tracks) lam C P reference w pub hSlots := by
  delta ProtocolNativeGraphFourPhysicalStartSpec
  intro x cut start jobs v d N g r deco count last first width pattern book tapes π setup sourceRounds bits targetOrder
    hClock hNext css hCSS columns fault hClean disclosure a raw q measured referencePast accepts origin next preDecoration original record hAll
  let starts (c : CCZ lam C) :=
    hStarts hClock hNext w pub hSelected css hCSS columns fault hClean disclosure a raw c (measured c) (hAll c)
  let zero : TargetOriginalFourRootPads v lam C := fun _ => 0
  obtain ⟨F₀,_,_,firstStart⟩ := starts (fun _ => 0) zero
  obtain ⟨_,_,A,aMeta⟩ := firstStart q
  have hALayout := aMeta.layout_eq
  have hAPlace := congrArg (fun B : TargetAcceptedLayout v d (Pprep lam C).n lam C => B.place) hALayout
  have hALayoutPerm := congrArg (fun B : TargetAcceptedLayout v d (Pprep lam C).n lam C => B.perm) hALayout
  have hAPerm : A.layout.perm = flatTrapPermutation A.run.π := hALayoutPerm.trans aMeta.permutation_eq.symm
  have entry (anchor : InitialBoundary Vfy beforeCCZ Pprep split tracks lam C)
      (hAnchorPlace : anchor.layout.place = F₀.originalWirePlacement)
      (hAnchorPerm : anchor.layout.perm = flatTrapPermutation anchor.run.π)
      (hAnchorCode : flatTrapPermutation anchor.run.π = π)
      (hAnchorOrders : anchor.run.orders = FourRosterReplay.secrets tapes)
      (key : CCZ lam C × TargetOriginalFourRootPads v lam C) :
      ∃ W : InitialBoundary Vfy beforeCCZ Pprep split tracks lam C,
        W.seed = NativeCCZKeyState.initial (Pprep lam C).n W.run.nodes ∧
        W.run.originalCCZForestStartPads W.layout W.jobs hSlots =
          targetOriginalForestPhysicalPadEquiv W.run (targetOriginalForestPadBanks W.run W.jobs key) ∧
        W.tape = (origin key.1 key.2).1 ∧ W.prior = original key.1 key.2 ∧
        W.tape.drop first = reference.drop first ∧ anchor.run.SuffixGeometryEq W.run ∧ W.layout.place = anchor.layout.place ∧
        last+W.run.horizon = prior.rounds x ∧ ProtocolOriginalForestTargetView prior bank retained W ∧
        W.layout.originalTargetCCZOrder = targetOrder ∧
        W.run.orders = anchor.run.orders ∧ W.run.orders = FourRosterReplay.secrets W.layout.tapes ∧
        record key W.layout ∧ (beforeCCZ.output (beforeCCZ.view x W.tape W.prior)).isSome = true := by
    obtain ⟨F,_,_,row⟩ := starts key.1 key.2
    obtain ⟨hPassed,hOperator,W,m⟩ := row q
    have h := physicalStart_geometry anchor W F F₀ m hAnchorPlace hAnchorPerm hAnchorCode hAnchorOrders hClock
    have hLayout := m.layout_eq
    have hOrder := congrArg
      (fun L : TargetAcceptedLayout v d (Pprep lam C).n lam C => FourRosterReplay.secrets L.tapes) hLayout
    have hMatches : record key F.targetAcceptedLayout := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,hOperator⟩
    have hRecord : record key W.layout := Eq.mpr (congrArg (record key) hLayout) hMatches
    have hAdmitted : (beforeCCZ.output (beforeCCZ.view x W.tape W.prior)).isSome = true := by
      rw [m.tape_eq,m.prior_eq]
      exact hPassed
    exact ⟨W,m.initial_eq,m.pads_eq,m.tape_eq,m.prior_eq,m.private_suffix,h.1,h.2.1,h.2.2.1,h.2.2.2,
      m.target_orders_eq,m.orders_eq.trans hAnchorOrders.symm,m.orders_eq.trans hOrder.symm,hRecord,hAdmitted⟩
  let anchorKeys := protocolCCZRecordedKeys S Vfy lam C first
    (origin (fun _ => 0) zero).1 (origin (fun _ => 0) zero).2 setup
  have hAnchorRecord : A.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes anchorKeys := by
    rw [aMeta.layout_eq]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨L,hGeometry,hOrders,hRows⟩ :=
    originalGraphFourPhysicalFamily_of_actual reference hSlots A (fun p => (origin p.1 p.2).1)
      (fun p => original p.1 p.2) (fun p W => record p W.layout ∧ (beforeCCZ.output (beforeCCZ.view x W.tape W.prior)).isSome = true)
      (entry A hAPlace hAPerm aMeta.permutation_eq aMeta.orders_eq)
  exact ⟨A,L,⟨anchorKeys,F₀,hAnchorRecord,hAPlace⟩,aMeta.initial_eq,hAPerm,aMeta.permutation_eq,aMeta.orders_eq,aMeta.private_suffix,hGeometry,hOrders,hRows⟩

end

end QSampVerif.HNTest.NativeMeasurement
