import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourCommonDecoration
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourAverageOrder
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourStartReference

set_option autoImplicit false
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix
open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

noncomputable section

set_option maxHeartbeats 95000

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation protocolPreparationRunTapes
  protocolPreparationFrontSetup adaptiveResourceHistory adaptivePathKraus originalGraphFourKeptOutput
  protocolNativeRetainedFourOutput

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

private abbrev StartBoundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (lam : ℕ) (C : TargetCircuit) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ

set_option genSizeOf false in
set_option maxHeartbeats 250000 in
/-- The actual physical start at one visible decoration reply of a
passing Four row, with the clear mass removed from the normalized ket. -/
structure OriginalGraphFourStartFactor
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C) where
  boundary : StartBoundary Vfy beforeCCZ Pprep split tracks lam C
  pads : OriginalCCZPhysicalBoundaryFamily boundary.run boundary.member 0 Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
  outer : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ
  marked : Fin (cczRootJobIndices boundary.run.jobs).length → Fin (14^D lam C) → Bool
  clear : Fin (cczRootJobIndices boundary.run.jobs).length → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ
  invariant : boundary.run.OriginalCCZForestClearInvariant marked 0 clear
  geometry : ∀ (p : boundary.run.originalCCZForestSlots lam C 0 boundary.member → Pad (Positions (V lam C))),
    boundary.run.SuffixGeometryEq (pads.witness p).run
  histories : ∀ (p : boundary.run.originalCCZForestSlots lam C 0 boundary.member → Pad (Positions (V lam C))),
    ProtocolOriginalForestTargetData prior bank retained offset boundary.layout.place order slots
    (pads.witness p) (pads.fresh p)
  weight : ℝ

def OriginalGraphFourStartFactor.read
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str}
    {order : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}
    (F : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots)
    (hDepth : 0 < D lam C) : Output lam C :=
  let A := F.boundary
  let R := A.run
  let placed := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let chart := R.originalCCZForestPlaceOn placed (R.originalCCZForestSlots lam C 0 A.member)
  let blank (x : Qubits (Pprep lam C).n) : ℂ := if (ambientPacketBasis chart x).2 = (fun _ => false) then 1 else 0
  let fresh := targetOriginalFreshPacketPlacement A.layout R A.jobs A.roster hDepth A.seed
  let K := R.originalCCZForestSlots lam C 0 A.member → Pad (Positions (V lam C))
  (Fintype.card K : ℂ)⁻¹ • ∑ p : K,
    let W := F.pads.witness p
    let ψ := R.originalCCZForestPureKet W.layout A.jobs 0 A.member
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots F.clear
      (occupiedPadValue p) order fresh (fun _ _ => 1) blank
    protocolNativeRetainedFourOutput Vfy lam C P (beforeCCZ.rounds (commonInput lam C)) W.tape W.prior
      (amplitudeDensity (F.outer *ᵥ ψ))

private theorem amplitudeDensity_smul_unit {A : Type*} (c : ℂ) (u : A → ℂ) :
    amplitudeDensity (c • u) = ((‖c‖ ^ 2 : ℝ) : ℂ) • amplitudeDensity u := by
  ext x y
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,star_mul]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
  ring

private theorem originalGraphFourNormalized_spectator
    {v d : ℕ} {jobs : List PreparationTreeKind} (P : Prover)
    (css : ∀ i : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v i))) (s : FourJobs jobs → ℂ)
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ)
    (η : Unit → ℂ) (c : OriginalRosterCCZRows v d jobs → ZMod 2 × ZMod 2) :
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let Q := FourOriginalRosterWords d width (Cuts jobs d)
    ∀ (root : ∀ i : FourJobs jobs, Key (width i))
      (G : Matrix (Qubits P.n) (Q × ((OriginalRosterCCZRows v d jobs → Bool) × Unit)) ℂ),
    let column (ζ : Unit → ℂ) := (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterCCZGraphComplement columns ζ)
    amplitudeDensity (G *ᵥ column η) = ((‖η ()‖ ^ 2 : ℝ) : ℂ) • amplitudeDensity (G *ᵥ column (fun _ => 1)) := by
  intro width pattern Q root G column
  have hComplement : originalRosterCCZGraphComplement columns η =
      η () • originalRosterCCZGraphComplement columns (fun _ : Unit => 1) := by
    funext ⟨z,⟨⟩⟩
    simp only [originalRosterCCZGraphComplement,Pi.smul_apply,smul_eq_mul,mul_one]
    exact mul_comm _ _
  have hColumn : column η = η () • column (fun _ => 1) := by
    change (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c 1 *ᵥ originalRosterCCZGraphComplement columns η) = _
    rw [hComplement,Matrix.mulVec_smul]
    funext z
    simp only [column,FourOriginalRosterClear.padded,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hColumn,Matrix.mulVec_smul,amplitudeDensity_smul_unit]

private abbrev DisclosurePath (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  Path P (front.rounds (commonInput lam C)) 1
private abbrev FourRawPath (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  Path P (front.rounds (commonInput lam C)+1) (Cuts (Jobs lam C) (D lam C))
private abbrev FourPauli (lam : ℕ) (C : TargetCircuit) :=
  ∀ i : Fin (Cuts (Jobs lam C) (D lam C)), Key (3*fourOriginalRosterWidth (D lam C)
    (originalRosterWidth (Jobs lam C) (V lam C)) i.val)
private abbrev DecorationPath (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  Path P (front.rounds (commonInput lam C)+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C)
private abbrev AfterFour (lam : ℕ) (C : TargetCircuit) :=
  FourOriginalRosterWords (D lam C) (originalRosterWidth (Jobs lam C) (V lam C)) (Cuts (Jobs lam C) (D lam C)) ×
    ((OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → Bool) × Unit)

def OriginalGraphFourStartFactor.matches
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str}
    {order : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}
    (cell : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots)
    (reference : Str) (bits base sourceRounds : ℕ)
    (columns : Cols lam C) (fault : Fault lam C) (weight : ℝ)
    (G : Matrix (Qubits P.n) (AfterFour lam C) ℂ) (q : DecorationPath front lam C P) : Prop :=
    let x := commonInput lam C
    let v := V lam C
    let d := D lam C
    let jobs := Jobs lam C
    let deco := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let first := (offset x).length
    let π := protocolPrivatePermutation lam C first reference
    let tapes := protocolPreparationRunTapes lam C first reference
    let A := cell.boundary
    let R := A.run
    ∃ (keys : List Str) (H : FourRosterReplay v d bits base (Pprep lam C).n sourceRounds
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys),
      A.layout.place = H.originalWirePlacement ∧
      A.seed = NativeCCZKeyState.initial (Pprep lam C).n R.nodes ∧
      A.layout.perm = flatTrapPermutation R.π ∧ flatTrapPermutation R.π = π ∧
      R.orders = FourRosterReplay.secrets tapes ∧ A.tape.drop first = reference.drop first ∧
      (∀ p,
        let W := cell.pads.witness p
        W.tape.drop first = reference.drop first ∧ W.run.orders = FourRosterReplay.secrets tapes ∧
        ∃ keys : List Str, W.layout.MatchesFourData bits base sourceRounds π tapes keys) ∧
      cell.marked = (fun j => fault (R.originalCCZForestStartJobIndex A.jobs j)) ∧
      cell.clear = (fun j => Sum.elim (R.originalCCZForestStartGraphLeaf A.jobs columns cell.marked j)
        (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) ∧
      cell.weight = weight * R.originalCCZForestStartGraphWeight A.jobs columns ∧
      cell.outer = (adaptivePathKraus P (H.originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count q [] *
        H.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) G).submatrix id H.originalRosterAfterFourCCZDecoration

/-- An exact sum of the normalized physical starts of the admitted
visible Four rows, with a uniform clear mass bound. -/
def OriginalGraphFourStartSum
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    (hDepth : 0 < D lam C) (mass : ℝ) (output : Output lam C)
    (certify : DisclosurePath front lam C P → FourRawPath front lam C P → FourPauli lam C → DecorationPath front lam C P →
      OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
        (split := split) (tracks := tracks) lam C P bank retained offset order slots → Prop) : Prop :=
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let d := D lam C
    let jobs := Jobs lam C
    let v := V lam C
    let N := Cuts jobs d
    let Dsc := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, Key (3*fourOriginalRosterWidth d (originalRosterWidth jobs v) i.val)
    let Deco := Path P (start+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C)
    ∃ (live : Dsc → Raw → Prop)
      (cell : ∀ a r, Q → live a r → Deco → OriginalGraphFourStartFactor
        (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks)
        lam C P bank retained offset order slots),
      (∀ a r q h t, 0 ≤ (cell a r q h t).weight ∧ (cell a r q h t).weight ≤ mass ∧ certify a r q t (cell a r q h t)) ∧
      output =
        ∑ a : Dsc, ∑ r : Raw, ∑ q : Q, if h : live a r then
          ∑ t : Deco, ((cell a r q h t).weight : ℂ) • (cell a r q h t).read hDepth
        else 0

theorem OriginalGraphFourStartSum.zero
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C) (hDepth : 0 < D lam C) (mass : ℝ)
    (certify : DisclosurePath front lam C P → FourRawPath front lam C P → FourPauli lam C → DecorationPath front lam C P →
      OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
        (split := split) (tracks := tracks) lam C P bank retained offset order slots → Prop) :
    OriginalGraphFourStartSum (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots hDepth mass 0 certify := by
  unfold OriginalGraphFourStartSum
  dsimp only
  exact ⟨fun _ _ => False,fun _ _ _ h => h.elim,fun _ _ _ h => h.elim,by simp⟩

/-- The live original physical factors use the actual code and order
tape and the same public Four history on the incoming graph ciphertext. -/
def OriginalGraphActualFourStartSum
    {S : QFHEScheme} {b : ℕ} {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : Slots lam C) (hDepth : 0 < D lam C) (bits base sourceRounds : ℕ)
    (observe : (Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Output lam C)
    (columns : Cols lam C) (fault : Fault lam C) (fourFault : FourJobs (Jobs lam C) → Fin (4^D lam C) → Bool) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((Rows lam C → Bool) × Unit) ℂ) (mass : ℝ) (output : Output lam C) : Prop :=
    let x := commonInput lam C
    let v := V lam C
    let d := D lam C
    let jobs := Jobs lam C
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let order (i : TargetCCZIndex lam C) := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
      (protocolDistillationOrderTable lam C (offset x).length reference)
    let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
    output = 0 ∨
    ∃ (css : ∀ j : FourJobs jobs, AddSubgroup (Word (width j))) (s : FourJobs jobs → ℂ)
      (F : FourOriginalRosterClear d width pattern css s 0)
      (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str)
      (weight : DisclosurePath front lam C P → FourRawPath front lam C P → FourPauli lam C → ℝ),
      ProtocolNativeOriginalGraphFourLiteralHistories S b front prior Vfy Pprep suffix offset physicalBase family
        lam C P reference observe w pub ∧
      (∀ i l, (F i).bad l = fourFault i l.val) ∧
      let zero : CCZ lam C := fun _ => 0
      let next := pub zero
      let initial := (w zero (fun _ _ => 0)).2
      let E := originalRosterSelectedGraphSplit v d jobs Unit
      let path (a : DisclosurePath front lam C P) (r : FourRawPath front lam C P) :=
        originalRosterReadPath P next start (beforeCCZ.msgBound x)
          (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a initial) r css
      let outer (a : DisclosurePath front lam C P) (r : FourRawPath front lam C P) (q : FourPauli lam C) :=
        (fourOriginalRosterFramedHistory (path a r).step (path a r).msg (path a r).raw (path a r).select
          (adaptivePathKraus P (fun _ => disclosure) cut 1 a initial * G.submatrix id E.symm)
          F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
      OriginalGraphFourStartSum (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
        (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots hDepth mass output
        (fun a r q t cell => cell.matches (front := front) reference bits base sourceRounds columns fault
          (‖η ()‖ ^ 2 * weight a r q) (outer a r q) t)

def ProtocolNativeOriginalGraphFourWeightedStartSumSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (slots : Slots lam C) (hDepth : 0 < D lam C) : Prop :=
    let x := commonInput lam C
    let v := V lam C
    let d := D lam C
    let jobs := Jobs lam C
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let deco := start+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let last := beforeCCZ.rounds x
    let Dsc := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, Key (3*fourOriginalRosterWidth d (originalRosterWidth jobs v) i.val)
    let Deco := Path P deco count
    let _width := originalRosterWidth jobs v
    let _pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let π := protocolPrivatePermutation lam C (offset x).length reference
    let tapes := protocolPreparationRunTapes lam C (offset x).length reference
    let order (i : TargetCCZIndex lam C) := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
      (protocolDistillationOrderTable lam C (offset x).length reference)
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take cut))).isSome = true) →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    prior.rounds x = last+protocolCCZDistillationRounds lam C →
    (∀ tape (tr : Transcript), tr.length < prior.rounds x →
      Vfy.next (Vfy.view x tape tr) = prior.next (prior.view x tape tr)) →
    ∀ (observe : (Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Output lam C)
      (columns : Cols lam C) (fault : Fault lam C)
      (η : Unit → ℂ) (G : Matrix (Qubits P.n) ((Rows lam C → Bool) × Unit) ℂ),
    (∀ i l, fault i l = false →
      let j := originalCCZRosterJobIndex jobs i
      ∃ z : ℂ, columns j (originalCCZRosterLeafIndex d i l) =
        z • (jobs[j.val]'j.isLt).plainResourceColumn v ((secrets tapes).getD j.val false) π) →
    ∀ (fourFault : FourJobs jobs → Fin (4^d) → Bool),
    OriginalGraphFourUniformResult (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ) (prior := prior)
      (V := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) lam C P reference observe columns fourFault η 1 G →
    let mass := bornWeight (fun y : Rows lam C → Bool => originalRosterGraphColumnVector columns η (y,()))
    let read (p : Rows lam C → ZMod 2 × ZMod 2) :=
      observe p (amplitudeDensity (G *ᵥ (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ
        originalRosterGraphColumnVector columns η)))
    OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
      bits (physicalBase x).length sourceRounds observe columns fault fourFault η G mass ((Fintype.card (Rows lam C → ZMod 2 × ZMod 2) : ℂ)⁻¹ • (∑ p, read p))

/-- Regroup the genuine graph pad average into uniformly padded
physical CCZ starts. The actual Four guard determines admission and
the graph clear mass bounds every inherited decoration coefficient. -/
theorem protocolNativeOriginalGraphFour_weightedStartSum
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained context targetSeed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (hPassing : ProtocolNativeGraphFourPassingCCZSpec (S := S) (b := b) (front := front)
      (beforeCCZ := beforeCCZ) (prior := prior) (V := Vfy) (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (family := family)
      (Ref := Unit) lam C P reference)
    (hStarts : ProtocolNativeGraphFourAdmittedPadStarts (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) bank retained split tracks lam C P reference)
    (slots : Slots lam C) (hDepth : 0 < D lam C) (hSeed : TargetInitialFromViewSpec context targetSeed) :
    ProtocolNativeOriginalGraphFourWeightedStartSumSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ) (prior := prior)
      (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (bank := bank) (retained := retained) (family := family) (split := split) (tracks := tracks)
      lam C P reference slots hDepth := by
  unfold ProtocolNativeOriginalGraphFourWeightedStartSumSpec
  intro x v d jobs cut start N deco count last Dsc Raw Q Deco width pattern π tapes order setup sourceRounds bits
    hPrior hTarget hFrontPass hPriorPass hClock hNext observe columns fault η G hClean fourFault hFour mass read
  obtain ⟨css,s,F,outer,weight,w,pub,hLiteral,hColumns,hFrame,hCSS,hBad,hOuter,hCommon,hWeight,hRef,hResult⟩ := hFour
  let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
  let decode o := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some o)
  let zero : CCZ lam C := fun _ => 0
  let path (a : Dsc) (r : Raw) (c : CCZ lam C) :=
    originalRosterReadPath (v := v) (d := d) (jobs := jobs) P (pub c) start (beforeCCZ.msgBound x)
      (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2) r css
  let pass (a : Dsc) (r : Raw) (c : CCZ lam C) :=
    ∃ measured, (path a r c).passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
  let live (a : Dsc) (r : Raw) := ∀ c, pass a r c
  let kept (c : CCZ lam C) (a : Dsc) (r : Raw) (root : TargetOriginalFourRootPads v lam C) :=
    originalGraphFourKeptOutput P front beforeCCZ Vfy lam C (fun l => (w c l).1) (fun l => (w c l).2)
      disclosure decode css (pub c) a r root
  let ket (ζ : Unit → ℂ) (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterCCZGraphComplement columns ζ)
  let readFour (ζ : Unit → ℂ) (c : CCZ lam C) (a : Dsc) (r : Raw) (root : TargetOriginalFourRootPads v lam C)
      (M : Matrix (Qubits P.n) (FourOriginalRosterWords d width N ×
        ((OriginalRosterCCZRows v d jobs → Bool) × Unit)) ℂ) :=
    kept c a r root (amplitudeDensity (M *ᵥ ket ζ c root))
  let atVisible (ζ : Unit → ℂ) (a : Dsc) (r : Raw) (q : Q) :=
    (Fintype.card (CCZ lam C) : ℂ)⁻¹ • ∑ c,
      (Fintype.card (TargetOriginalFourRootPads v lam C) : ℂ)⁻¹ • ∑ root, readFour ζ c a r root (outer zero a r q)
  have hRegroup := originalGraphFourUniform_averageOrder zero outer weight (readFour η) hCommon
  have hSelected := protocolNativeGraphFourSelectedPrefixes S b front prior Vfy Pprep suffix offset physicalBase family
    lam C P reference observe w pub hLiteral
  have hGuard := (ProtocolNativeGraphFourSelectedPrefixes.readPath_eq (beforeCCZ := beforeCCZ)
    lam C P reference w pub hSelected).sharedAcceptance
  have hStart := protocolNativeGraphFour_physicalStart lam C P reference hStarts w pub hSelected slots
  let exactOuter (a : Dsc) (r : Raw) (q : Q) :=
    (fourOriginalRosterFramedHistory (path a r zero).step (path a r zero).msg (path a r zero).raw
      (path a r zero).select (adaptivePathKraus P (fun _ => disclosure) cut 1 a (w zero (fun _ _ => 0)).2 *
        G.submatrix id (originalRosterSelectedGraphSplit v d jobs Unit).symm) F
      (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
  have hExactOuter (a : Dsc) (r : Raw) (q : Q) : outer zero a r q = exactOuter a r q := hOuter zero a r q
  let scaled (a : Dsc) (r : Raw) (q : Q) := ‖η ()‖ ^ 2 * weight zero a r q
  have hRow (a : Dsc) (r : Raw) (q : Q) (hp : live a r) :
      ∃ cell : Deco → OriginalGraphFourStartFactor
          (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks)
          lam C P bank retained offset order slots,
        (∀ t, 0 ≤ (cell t).weight ∧ (cell t).weight ≤ mass ∧
          (cell t).matches (front := front) reference bits (physicalBase x).length sourceRounds columns fault
            (scaled a r q) (exactOuter a r q) t) ∧
        (weight zero a r q : ℂ) • atVisible η a r q =
          ∑ t : Deco, ((cell t).weight : ℂ) • (cell t).read hDepth := by
    have hScale : 0 ≤ scaled a r q := mul_nonneg (sq_nonneg _) (hWeight zero a r q).1
    have hAvg := protocolNativeGraphFour_commonDecorationAverage lam C P reference hPassing w pub slots hDepth hSeed
      (scaled a r q) hScale hStart hPrior hTarget hFrontPass hPriorPass hClock hNext observe hLiteral css s hFrame hCSS
      columns fault hClean (fun _ => 1) 1 disclosure a r (outer zero a r q) hp
    obtain ⟨A,L,operators,keys,H,hOperators,hAnchor,hData,hInv,hEq⟩ := hAvg
    simp only [Matrix.one_mulVec] at hOperators
    let cell (t : Deco) : OriginalGraphFourStartFactor
        (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks)
        lam C P bank retained offset order slots :=
      { boundary := A t
        pads := L t
        outer := operators t
        marked := fun j => fault ((A t).run.originalCCZForestStartJobIndex (A t).jobs j)
        clear := fun j => Sum.elim
          ((A t).run.originalCCZForestStartGraphLeaf (A t).jobs columns
            (fun j => fault ((A t).run.originalCCZForestStartJobIndex (A t).jobs j)) j)
          (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
        invariant := (hInv t).1
        geometry := fun p => (hData t p).1
        histories := fun p => (hData t p).2.1
        weight := scaled a r q * (A t).run.originalCCZForestStartGraphWeight (A t).jobs columns }
    refine ⟨cell,fun t => ⟨(hInv t).2,?_,?_⟩,?_⟩
    · exact originalRosterGraphFour_startWeight_le (A t).run (A t).jobs columns η
        (weight zero a r q) css s F hColumns (hWeight zero a r q).2
    · obtain ⟨hPlace,hInitial,hPerm,hCode,hOrders,hSuffix⟩ := hAnchor t
      refine ⟨keys,H,hPlace,hInitial,hPerm,hCode,hOrders,hSuffix,?_,rfl,rfl,rfl,?_⟩
      · exact fun p => (hData t p).2.2
      · exact (hOperators t).trans (congrArg (fun M =>
          (adaptivePathKraus P (H.originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count t [] *
            H.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) M).submatrix id H.originalRosterAfterFourCCZDecoration)
          (hExactOuter a r q))
    · have hSpectator (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :
          readFour η c a r root (outer zero a r q) = ((‖η ()‖ ^ 2 : ℝ) : ℂ) •
            readFour (fun _ => 1) c a r root (outer zero a r q) := by
        change kept c a r root (amplitudeDensity (outer zero a r q *ᵥ ket η c root)) = _
        rw [originalGraphFourNormalized_spectator P css s columns η c root (outer zero a r q),map_smul]
      have hVisible : atVisible η a r q = ((‖η ()‖ ^ 2 : ℝ) : ℂ) • atVisible (fun _ => 1) a r q := by
        simp only [atVisible,hSpectator,Finset.smul_sum,smul_comm (((‖η ()‖ ^ 2 : ℝ) : ℂ))]
      rw [hVisible,smul_smul,mul_comm (weight zero a r q : ℂ),← Complex.ofReal_mul]
      exact hEq
  let cell (a : Dsc) (r : Raw) (q : Q) (hp : live a r) := (hRow a r q hp).choose
  unfold OriginalGraphActualFourStartSum
  refine Or.inr ⟨css,s,F,w,pub,weight zero,hLiteral,hBad,?_⟩
  unfold OriginalGraphFourStartSum
  refine ⟨live,cell,fun a r q h t => (hRow a r q h).choose_spec.1 t,?_⟩
  refine hResult.trans (hRegroup.trans ?_)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hp : live a r
  · rw [dif_pos hp]
    exact (hRow a r q hp).choose_spec.2
  · rw [dif_neg hp]
    have hFailed : ∀ c, ¬ pass a r c := (hGuard css disclosure a r).resolve_left hp
    have hZero (c : CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :
        readFour η c a r root (outer zero a r q) = 0 := by
      have h := (hPassing hPrior hTarget hFrontPass hPriorPass observe w pub disclosure hLiteral css s hFrame
        columns η 1 c a r root (outer zero a r q)).1 (hFailed c)
      change kept c a r root = 0 at h
      simp only [h,LinearMap.zero_apply,readFour]
    simp only [hZero,Finset.sum_const_zero,smul_zero]

end

end QSampVerif.HNTest.NativeMeasurement
