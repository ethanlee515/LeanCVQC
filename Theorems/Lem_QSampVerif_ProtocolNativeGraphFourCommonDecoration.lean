import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPassingCCZ
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPhysicalStart
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPhysicalAverage
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourDecoratedOuter
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourSharedGuard

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPrivatePermutation protocolPreparationRunTapes protocolCCZRecordedKeys
  adaptiveResourceHistory adaptivePathKraus originalGraphFourKeptOutput fourOriginalRosterKeyEquiv
  protocolNativeRetainedFourOutput

open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : FourJobs (Jobs lam C), Fin (4^D lam C) → Key (originalRosterWidth (Jobs lam C) (V lam C) j)
private abbrev Rows (lam : ℕ) (C : TargetCircuit) :=
  Σ a : PreparationRosterLeaf (D lam C) (Jobs lam C), Fin ((Jobs lam C)[a.1].resourceRows (V lam C))
private abbrev CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    Word ((Jobs lam C)[j].resourceRows (V lam C)) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

private theorem samePlacement
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys keys' : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (F : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys') :
    R.originalWirePlacement = F.originalWirePlacement :=
  preparationRosterWirePlacement_eq_of_publicSelection v d base ambient jobs bits sourceRounds bits sourceRounds
    π π tapes keys tapes keys' R.rows F.rows R.fits F.fits R.keyCount F.keyCount (fun _ => rfl)

private theorem publicDecoration_eq_of_matchesFourData
    {v d bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v d ambient lam C)
    (F : FourRosterReplay v d bits base ambient sourceRounds gates reports π (Jobs lam C) tapes keys)
    (h : B.MatchesFourData bits base sourceRounds π tapes keys)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (cap : ℕ) :
    (B.fourReplay gates reports slots).originalRosterPublicDecorationNext cap =
      F.originalRosterPublicDecorationNext cap := by
  have hEq := B.eq_of_matchesFourData F h
  subst B
  rfl

def ProtocolNativeGraphFourCommonDecorationAverageSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str)
    (slots : Slots lam C) (hDepth : 0 < D lam C)
    (fourWeight : ℝ) : Prop :=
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
    let _book := fourOriginalRosterKeyEquiv d width pattern
    let tapes := protocolPreparationRunTapes lam C first reference
    let π := protocolPrivatePermutation lam C first reference
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C first reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let targetOrder (i : TargetCCZIndex lam C) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C first reference)
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take cut))).isSome = true) →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    prior.rounds x = last+protocolCCZDistillationRounds lam C →
    (∀ tape (tr : Transcript), tr.length < prior.rounds x →
      Vfy.next (Vfy.view x tape tr) = prior.next (prior.view x tape tr)) →
    ∀ (observe : (Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ProtocolNativeOriginalGraphFourLiteralHistories S b front prior Vfy Pprep suffix offset physicalBase family
      lam C P reference observe w pub →
    ∀ (css : ∀ i : FourJobs jobs, AddSubgroup (Word (width i))) (s : FourJobs jobs → ℂ),
    (∀ i : FourJobs jobs, let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) = cssAmplitudes (css i) (s i)) →
    (∀ (i : FourJobs jobs) (y : Fin 3 → Word (width i)),
      let j := originalRosterJobIndex jobs i
      preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y) →
    ∀ (columns : Cols lam C) (fault : Fault lam C),
    (∀ i l, fault i l = false →
      let j := originalCCZRosterJobIndex jobs i
      ∃ z : ℂ, columns j (originalCCZRosterLeafIndex d i l) =
        z • jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) →
    ∀ (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ) (disclosure : Str)
      (a : Path P cut 1) (raw : Path P start N)
      (G : Matrix (Qubits P.n) (FourOriginalRosterWords d width N ×
        ((OriginalRosterCCZRows v d jobs → Bool) × Ref)) ℂ),
    let decode o := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some o)
    let path (c : CCZ lam C) :=
      originalRosterReadPath (v := v) (d := d) (jobs := jobs) P (pub c) start (beforeCCZ.msgBound x)
        (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2) raw css
    let pass (c : CCZ lam C) := ∃ measured, (path c).passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
    let kept (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
      originalGraphFourKeptOutput P front beforeCCZ Vfy lam C (fun l => (w c l).1) (fun l => (w c l).2)
        disclosure decode css (pub c) a raw root (amplitudeDensity (G *ᵥ
          (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
            (mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η)))
    (∀ c, pass c) →
    ∃ (A : Path P deco count → OriginalCCZBoundaryRealization v d (Pprep lam C).n lam C Vfy x last g r 0 split tracks)
      (L : ∀ q, OriginalCCZPhysicalBoundaryFamily (A q).run (A q).member 0 Vfy x last g r split tracks lam C)
      (G' : Path P deco count → Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
      (anchorKeys : List Str)
      (anchor : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds g r π jobs tapes anchorKeys),
      let placed (q : Path P deco count) :=
        (A q).run.targetOriginalCCZForestPlace (A q).layout (A q).jobs (A q).roster hDepth (A q).seed
      let chart (q : Path P deco count) :=
        (A q).run.originalCCZForestPlaceOn (placed q) ((A q).run.originalCCZForestSlots lam C 0 (A q).member)
      let blank (q : Path P deco count) (z : Qubits (Pprep lam C).n) : ℂ :=
        if (ambientPacketBasis (chart q) z).2 = (fun _ => false) then 1 else 0
      let fresh (q : Path P deco count) :=
        targetOriginalFreshPacketPlacement (A q).layout (A q).run (A q).jobs (A q).roster hDepth (A q).seed
      let marked (q : Path P deco count) (j : Fin (cczRootJobIndices (A q).run.jobs).length) :=
        fault ((A q).run.originalCCZForestStartJobIndex (A q).jobs j)
      let leaf (q : Path P deco count) := (A q).run.originalCCZForestStartGraphLeaf (A q).jobs columns (marked q)
      let clear (q : Path P deco count) (j : Fin (cczRootJobIndices (A q).run.jobs).length) :=
        Sum.elim (leaf q j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
      let forestWeight (q : Path P deco count) := (A q).run.originalCCZForestStartGraphWeight (A q).jobs columns
      let normalized (q : Path P deco count)
          (p : (A q).run.originalCCZForestSlots lam C 0 (A q).member → Pad (Positions v)) :=
        let W := (L q).witness p
        let ψ := (A q).run.originalCCZForestPureKet W.layout (A q).jobs 0 (A q).member
          g r slots (clear q) (occupiedPadValue p) targetOrder (fresh q) (fun _ _ => 1) (blank q)
        protocolNativeRetainedFourOutput Vfy lam C P last W.tape W.prior (amplitudeDensity (G' q *ᵥ ψ))
      (∀ q, G' q = (adaptivePathKraus P (anchor.originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count q [] *
        anchor.originalRosterAfterFourCCZOuter (aux *ᵥ η) G).submatrix id anchor.originalRosterAfterFourCCZDecoration) ∧
      (∀ q, (A q).layout.place = anchor.originalWirePlacement ∧
        (A q).seed = NativeCCZKeyState.initial (Pprep lam C).n (A q).run.nodes ∧
        (A q).layout.perm = flatTrapPermutation (A q).run.π ∧ flatTrapPermutation (A q).run.π = π ∧
        (A q).run.orders = FourRosterReplay.secrets tapes ∧ (A q).tape.drop first = reference.drop first) ∧
      (∀ q (p : (A q).run.originalCCZForestSlots lam C 0 (A q).member → Pad (Positions v)),
        let W := (L q).witness p
        (A q).run.SuffixGeometryEq W.run ∧
          ProtocolOriginalForestTargetData prior bank retained offset (A q).layout.place targetOrder slots W ((L q).fresh p) ∧
          W.tape.drop first = reference.drop first ∧ W.run.orders = FourRosterReplay.secrets tapes ∧
          ∃ keys : List Str, W.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes keys) ∧
      (∀ q, (A q).run.OriginalCCZForestClearInvariant (marked q) 0 (clear q) ∧ 0 ≤ fourWeight * forestWeight q) ∧
      (fourWeight : ℂ) • ((Fintype.card (CCZ lam C) : ℂ)⁻¹ •
        ∑ c, (Fintype.card (TargetOriginalFourRootPads v lam C) : ℂ)⁻¹ • ∑ root, kept c root) =
        ∑ q : Path P deco count, ((fourWeight * forestWeight q : ℝ) : ℂ) •
          ((Fintype.card ((A q).run.originalCCZForestSlots lam C 0 (A q).member → Pad (Positions v)) : ℂ)⁻¹ •
            ∑ p, normalized q p)

/-- The kept average of a passing Four row is a weighted sum of
original CCZ start-pad averages. Each decoration reply shares one
outer operator across the physical pad and history witnesses. -/
theorem protocolNativeGraphFour_commonDecorationAverage
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained context targetSeed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (hPassing : ProtocolNativeGraphFourPassingCCZSpec (S := S) (b := b) (front := front)
      (beforeCCZ := beforeCCZ) (prior := prior) (V := Vfy) (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (family := family)
      (Ref := Ref) lam C P reference)
    (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str)
    (slots : Slots lam C) (hDepth : 0 < D lam C) (hSeed : TargetInitialFromViewSpec context targetSeed)
    (fourWeight : ℝ) (hFourWeight : 0 ≤ fourWeight)
    (hStart : ProtocolNativeGraphFourPhysicalStartSpec S b front beforeCCZ prior Vfy (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained)
      (family := family) (split := split) (tracks := tracks) lam C P reference w pub slots) :
    ProtocolNativeGraphFourCommonDecorationAverageSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := Vfy)
      (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (bank := bank)
      (retained := retained) (family := family) (split := split) (tracks := tracks) (Ref := Ref)
      lam C P reference w pub slots hDepth fourWeight := by
  unfold ProtocolNativeGraphFourCommonDecorationAverageSpec
  intro x cut start jobs v d N g r deco count last first width pattern book tapes π setup sourceRounds bits targetOrder
    hPrior hTarget hFrontPass hPriorPass hClock hNext observe hLiteral css s hFrame hCSS columns fault hClean
    η aux disclosure a raw G decode path pass kept hAll
  let measured (c : CCZ lam C) := (hAll c).choose
  let origin (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) := w c (book.symm (root,measured c))
  let next (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) (tr : Transcript) :=
    (Vfy.next (Vfy.view x (origin c root).1 tr)).take (Vfy.msgBound x)
  let full (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    adaptiveResourceHistory P (pub c) start N raw (adaptiveResourceHistory P (next c root) cut 1 a (origin c root).2)
  let record (q : Path P deco count) (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    adaptiveResourceHistory P (next c root) deco count q (full c root)
  let keys (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    protocolCCZRecordedKeys S Vfy lam C first (origin c root).1 (origin c root).2 setup
  have hStarts (q : Path P deco count) :=
    hStart hClock hNext css hCSS columns fault hClean disclosure a raw q measured (fun c => (hAll c).choose_spec)
  let A (q : Path P deco count) := (hStarts q).choose
  let L (q : Path P deco count) := (hStarts q).choose_spec.choose
  have hAnchor (q : Path P deco count) := (hStarts q).choose_spec.choose_spec
  have hGeometry (q : Path P deco count) := (hAnchor q).2.2.2.2.2.2.1
  have hOrders (q : Path P deco count) := (hAnchor q).2.2.2.2.2.2.2.1
  have hRows (q : Path P deco count) := (hAnchor q).2.2.2.2.2.2.2.2
  have hPasses (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    (hPassing hPrior hTarget hFrontPass hPriorPass observe w pub disclosure hLiteral css s hFrame
      columns η aux c a raw root G).2 (hAll c)
  let F (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) := (hPasses c root).choose
  have hPad (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) := (hPasses c root).choose_spec.1
  have hOutput (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    (hPasses c root).choose_spec.2.2.2.2.2.2.2.2.2
  let zero : TargetOriginalFourRootPads v lam C := fun _ => 0
  let H := F (fun _ => 0) zero
  let G' (q : Path P deco count) :=
    (adaptivePathKraus P (H.originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count q [] *
      H.originalRosterAfterFourCCZOuter (aux *ᵥ η) G).submatrix id H.originalRosterAfterFourCCZDecoration
  let read (q : Path P deco count) (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    protocolNativeRetainedFourOutput Vfy lam C P last (origin c root).1 (record q c root)
      (amplitudeDensity (G' q *ᵥ (F c root).originalRosterAfterFourCCZDecoratedCipher
        (originalRosterGraphPaddedColumns (F c root).originalRosterSelectedGraphPadTable columns)))
  have hKept : ∀ c root, kept c root = ∑ q, read q c root := by
    intro c root
    refine (hOutput c root).trans (Finset.sum_congr rfl (fun q _ => ?_))
    let E := originalGraphFourStartPadEquiv (A q).run (A q).jobs (A q).member
    let p := E.symm (c,root)
    let word := originalGraphFourStartPadWord (A q).run (A q).jobs (A q).member p
    have hWord : word = (c,root) := E.apply_symm_apply _
    have h := hRows q p
    dsimp only at h
    have hTape₀ := h.1
    have hRecord₀ := h.2.1
    have hMatch₀ := h.2.2.2.2.1.1
    have hKraus₀ := h.2.2.2.2.1.2
    have hAccepted₀ := h.2.2.2.2.2
    let W := (L q).witness p
    change W.tape = (origin word.1 word.2).1 at hTape₀
    change W.prior = record q word.1 word.2 at hRecord₀
    have hTape : W.tape = (origin c root).1 :=
      Eq.ndrec (motive := fun key : CCZ lam C × TargetOriginalFourRootPads v lam C => W.tape = (origin key.1 key.2).1) hTape₀ hWord
    have hRecord : W.prior = record q c root :=
      Eq.ndrec (motive := fun key : CCZ lam C × TargetOriginalFourRootPads v lam C => W.prior = record q key.1 key.2) hRecord₀ hWord
    have hAccepted : (beforeCCZ.output (beforeCCZ.view x (origin c root).1 (record q c root))).isSome = true := by
      rw [← hTape, ← hRecord]
      exact hAccepted₀
    have hF : (F c root).originalRosterSelectedGraphPadTable =
        (originalRosterSelectedGraphPadSplit v d jobs).symm (book.symm (root,measured c),c) := hPad c root
    have hMatch : W.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes (keys c root) :=
      Eq.ndrec (motive := fun key : CCZ lam C × TargetOriginalFourRootPads v lam C => W.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes
        (keys key.1 key.2)) hMatch₀ hWord
    have hPolicy := publicDecoration_eq_of_matchesFourData W.layout (F c root) hMatch slots (Vfy.msgBound x)
    have hKraus : adaptivePathKraus P (next c root) deco count q (full c root) =
        adaptivePathKraus P ((W.layout.fourReplay g r slots).originalRosterPublicDecorationNext (Vfy.msgBound x))
          deco count q [] :=
      Eq.ndrec (motive := fun key : CCZ lam C × TargetOriginalFourRootPads v lam C => adaptivePathKraus P (next key.1 key.2) deco count q (full key.1 key.2) =
        adaptivePathKraus P ((W.layout.fourReplay g r slots).originalRosterPublicDecorationNext (Vfy.msgBound x))
          deco count q []) hKraus₀ hWord
    rw [hPolicy] at hKraus
    have hOuter := (originalGraphFour_decoratedOuter_common (F c root) H (samePlacement (F c root) H)
      P (Vfy.msgBound x) deco count (aux *ᵥ η) G).1 q
    change (if (beforeCCZ.output (beforeCCZ.view x (origin c root).1 (record q c root))).isSome then
      protocolNativeRetainedFourOutput Vfy lam C P last (origin c root).1 (record q c root)
        (amplitudeDensity (((adaptivePathKraus P (next c root) deco count q (full c root) *
          (F c root).originalRosterAfterFourCCZOuter (aux *ᵥ η) G).submatrix id
          (F c root).originalRosterAfterFourCCZDecoration) *ᵥ
          (F c root).originalRosterAfterFourCCZDecoratedCipher (originalRosterGraphPaddedColumns
            ((originalRosterSelectedGraphPadSplit v d jobs).symm (book.symm (root,measured c),c)) columns)))
      else 0) = read q c root
    refine (if_pos hAccepted).trans ?_
    apply congrArg (fun ket => protocolNativeRetainedFourOutput Vfy lam C P last (origin c root).1
      (record q c root) (amplitudeDensity ket))
    refine congrArg₂ (fun (K : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) ψ => K *ᵥ ψ) ?_ ?_
    · exact (congrArg (fun K => (K * (F c root).originalRosterAfterFourCCZOuter (aux *ᵥ η) G).submatrix id
        (F c root).originalRosterAfterFourCCZDecoration) hKraus).trans hOuter
    · exact congrArg (fun pad => (F c root).originalRosterAfterFourCCZDecoratedCipher
        (originalRosterGraphPaddedColumns pad columns)) hF.symm
  have hPhysical (q : Path P deco count) (p : (A q).run.originalCCZForestSlots lam C 0 (A q).member → Pad (Positions v)) :
      let word := originalGraphFourStartPadWord (A q).run (A q).jobs (A q).member p
      let W := (L q).witness p
      ∃ (keys : List Str) (F : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds g r π jobs tapes keys),
        (A q).run.SuffixGeometryEq W.run ∧
        ProtocolOriginalForestTargetData prior bank retained offset (A q).layout.place targetOrder slots W ((L q).fresh p) ∧
        W.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes keys ∧
        read q word.1 word.2 = protocolNativeRetainedFourOutput Vfy lam C P last W.tape W.prior
          (amplitudeDensity (G' q *ᵥ F.originalRosterAfterFourCCZDecoratedCipher
            (originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns))) := by
    intro word W
    have h := hRows q p
    dsimp only at h
    have hTape := h.1
    have hRecord := h.2.1
    have hData := h.2.2.2.1
    have hMatch := h.2.2.2.2.1.1
    refine ⟨keys word.1 word.2,F word.1 word.2,hGeometry q p,hData,hMatch,?_⟩
    change W.tape = (origin word.1 word.2).1 at hTape
    change W.prior = record q word.1 word.2 at hRecord
    let ψ := (F word.1 word.2).originalRosterAfterFourCCZDecoratedCipher
      (originalRosterGraphPaddedColumns (F word.1 word.2).originalRosterSelectedGraphPadTable columns)
    exact congrArg₂ (fun (tape : Str) (tr : Transcript) =>
      protocolNativeRetainedFourOutput Vfy lam C P last tape tr (amplitudeDensity (G' q *ᵥ ψ)))
      hTape.symm hRecord.symm

  have hAverage := protocolNativeGraphFour_physicalAverage (prior := prior) (bank := bank) (retained := retained)
    (offset := offset) (bits := bits) (base := (physicalBase x).length) (sourceRounds := sourceRounds)
    (π := π) (tapes := tapes) P A L hSeed hDepth slots columns fault targetOrder G' kept read hKept hClean hPhysical
  refine ⟨A,L,G',keys (fun _ => 0) zero,H,fun _ => rfl,?_,?_,
    fun q => ⟨(hAverage.1 q).1,mul_nonneg hFourWeight (hAverage.1 q).2⟩,?_⟩
  · intro q
    let h := hAnchor q
    let F₀ := h.1.choose_spec.choose
    have hPlace : (A q).layout.place = F₀.originalWirePlacement := h.1.choose_spec.choose_spec.2
    exact ⟨hPlace.trans (samePlacement F₀ H),h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · intro q p W
    let h := hRows q p
    have hOrder := (hOrders q p).1.trans (hAnchor q).2.2.2.2.1
    exact ⟨hGeometry q p,h.2.2.2.1,h.2.2.1,hOrder,⟨_,h.2.2.2.2.1.1⟩⟩
  · rw [hAverage.2,Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_smul,Complex.ofReal_mul]

end

end QSampVerif.HNTest.NativeMeasurement
