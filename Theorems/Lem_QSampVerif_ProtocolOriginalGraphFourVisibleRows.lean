import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum
import Theorems.Lem_QSampVerif_ProtocolNativeRetainedFourReadout
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphFourVisibleReference
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderSelection

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12600
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs NativeFixedTranscript.Path

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Cuts (lam : ℕ) (C : TargetCircuit) := (fourPreparationJobIndices (Jobs lam C)).length*(fourTreeNodeOrder (D lam C)).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Width (lam : ℕ) (C : TargetCircuit) := FourRosterReplay.originalRosterWidth (Jobs lam C) (V lam C)
private abbrev Pattern (lam : ℕ) (C : TargetCircuit) (j : Fin (fourPreparationJobIndices (Jobs lam C)).length) :=
  (Jobs lam C)[originalRosterJobIndex (Jobs lam C) j].distillationOrientation (V lam C)
private abbrev Rows (lam : ℕ) (C : TargetCircuit) :=
  Σ a : PreparationRosterLeaf (D lam C) (Jobs lam C), Fin ((Jobs lam C)[a.1].resourceRows (V lam C))
private abbrev CCZ (lam : ℕ) (C : TargetCircuit) := OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2
private abbrev Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (fourPreparationJobIndices (Jobs lam C)).length, Fin (4^D lam C) → Key (Width lam C j)
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) → Word ((Jobs lam C)[j].resourceRows (V lam C)) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev FourFault (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (Jobs lam C)).length → Fin (4^D lam C) → Bool
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ
private abbrev Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

/-- A visible Four row records the disclosure reply, raw Four replies, framed
Pauli label, and final decoration reply. -/
abbrev OriginalGraphFourVisibleRow (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  let cut := front.rounds (commonInput lam C)
  let start := cut+1
  Path P cut 1 × Path P start (Cuts lam C) ×
    (∀ i : Fin (Cuts lam C), Key (3*fourOriginalRosterWidth (D lam C) (Width lam C) i.val)) ×
    Path P (start+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C)

def OriginalGraphFourVisibleRowsSpec
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    (hDepth : 0 < D lam C) (mass : ℝ) (output : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) : Prop :=
    let Row := OriginalGraphFourVisibleRow front lam C P
    let Factor := OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots
    ∀ cert : Row → Factor → Prop,
    OriginalGraphFourStartSum (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots hDepth mass output
      (fun a r q t cell => cert (a,r,q,t) cell) →
    ∃ cell : Row → Option Factor,
      (∀ r f, cell r = some f → 0 ≤ f.weight ∧ f.weight ≤ mass ∧ cert r f) ∧
      output = ∑ r : Row, (cell r).elim 0 (fun f => (f.weight : ℂ) • f.read hDepth)

/-- Regroup the actual Four start sum on the single finite visible row type.
Only those rows that have a passing physical start carry a continuation. -/
theorem OriginalGraphFourStartSum.visibleRows
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    (hDepth : 0 < D lam C) (mass : ℝ) (output : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    OriginalGraphFourVisibleRowsSpec (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots hDepth mass output := by
  delta OriginalGraphFourVisibleRowsSpec
  intro Row Factor cert h
  unfold OriginalGraphFourStartSum at h
  obtain ⟨live,cell,hCell,hOut⟩ := h
  let f (r : Row) : Option Factor := if hu : live r.1 r.2.1 then some (cell r.1 r.2.1 r.2.2.1 hu r.2.2.2) else none
  refine ⟨f,?_,?_⟩
  · intro r F hF
    unfold f at hF
    split at hF
    · rename_i hr
      obtain rfl := Option.some.inj hF
      exact hCell r.1 r.2.1 r.2.2.1 hr r.2.2.2
    · contradiction
  · rw [hOut]
    rw [show (∑ r : Row, (f r).elim 0 (fun F => (F.weight : ℂ) • F.read hDepth)) =
      ∑ a, ∑ r, ∑ q, ∑ t, (f (a,r,q,t)).elim 0 (fun F => (F.weight : ℂ) • F.read hDepth) from by
        dsimp only [Row,OriginalGraphFourVisibleRow]
        simp only [Fintype.sum_prod_type]]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hr : live a r
    · simp only [f,dif_pos hr,Option.elim_some]
    · simp only [f,dif_neg hr,Option.elim_none,Finset.sum_const_zero]

variable {S : QFHEScheme} {b : ℕ} {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
  {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
  {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}

private abbrev Observe (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  (Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Output lam C
private abbrev Ordering (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (reference : Str) (i : TargetCCZIndex lam C) :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
    (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length reference)

/-- A visible start carries actual public Four histories, the exceptional-copy
ledger, the normalized graph columns, and its original preparation tape. -/
def OriginalGraphFourVisibleWitness
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : Slots lam C) (bits base sourceRounds : ℕ) (observe : Observe lam C P)
    (columns : Cols lam C) (fault : Fault lam C) (fourFault : FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((Rows lam C → Bool) × Unit) ℂ)
    (row : OriginalGraphFourVisibleRow front lam C P)
    (cell : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) lam C P bank retained offset (Ordering lam C offset reference) slots) : Prop :=
  let x := commonInput lam C
  let cut := front.rounds x
  let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
  ∃ (css : ∀ j, AddSubgroup (Word (Width lam C j))) (s : Fin (fourPreparationJobIndices (Jobs lam C)).length → ℂ)
    (F : FourOriginalRosterClear (D lam C) (Width lam C) (Pattern lam C) css s 0)
    (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str) (coeff : ℝ),
    ProtocolNativeOriginalGraphFourLiteralHistories S b front prior Vfy Pprep suffix offset physicalBase family
      lam C P reference observe w pub ∧
    (∀ i l, (F i).bad l = fourFault i l.val) ∧
    let zero : CCZ lam C := fun _ => 0
    let initial := (w zero (fun _ _ => 0)).2
    let E := originalRosterSelectedGraphSplit (V lam C) (D lam C) (Jobs lam C) Unit
    let path := originalRosterReadPath P (pub zero) (cut+1) (beforeCCZ.msgBound x)
      (adaptiveResourceHistory P (fun _ => disclosure) cut 1 row.1 initial) row.2.1 css
    let M := (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
      (adaptivePathKraus P (fun _ => disclosure) cut 1 row.1 initial * G.submatrix id E.symm)
      F (fourOriginalRosterPauliRow row.2.2.1) (Cuts lam C) (fun _ => 0)).1
    cell.matches (front := front) reference bits base sourceRounds columns fault (‖η ()‖^2 * coeff) M row.2.2.2

def OriginalGraphFourVisibleSourceSpec
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : Slots lam C) (hDepth : 0 < D lam C) (bits base sourceRounds : ℕ) (observe : Observe lam C P)
    (columns : Cols lam C) (fault : Fault lam C) (fourFault : FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((Rows lam C → Bool) × Unit) ℂ) (mass : ℝ) (output : Output lam C) : Prop :=
  let Row := OriginalGraphFourVisibleRow front lam C P
  let Factor := OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset (Ordering lam C offset reference) slots
  ∃ cell : Row → Option Factor,
    (∀ r f, cell r = some f → 0 ≤ f.weight ∧ f.weight ≤ mass ∧
      OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase)
        (family := family) lam C P bank retained offset reference slots bits base sourceRounds observe columns fault fourFault η G r f) ∧
    output = ∑ r : Row, (cell r).elim 0 (fun f => (f.weight : ℂ) • f.read hDepth)

theorem originalGraphActualFourStartSum_visibleRows
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : Slots lam C) (hDepth : 0 < D lam C) (bits base sourceRounds : ℕ) (observe : Observe lam C P)
    (columns : Cols lam C) (fault : Fault lam C) (fourFault : FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((Rows lam C → Bool) × Unit) ℂ) (mass : ℝ) (output : Output lam C)
    (start : OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
      bits base sourceRounds observe columns fault fourFault η G mass output) :
    OriginalGraphFourVisibleSourceSpec (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
      bits base sourceRounds observe columns fault fourFault η G mass output := by
  delta OriginalGraphFourVisibleSourceSpec
  intro Row Factor
  unfold OriginalGraphActualFourStartSum at start
  rcases start with hz | ⟨css,s,F,w,pub,weight,hLiteral,hBad,start⟩
  · refine ⟨fun _ => none,?_,?_⟩
    · intro r f hf
      change none = some f at hf
      contradiction
    · simpa only [Option.elim_none,Finset.sum_const_zero] using hz
  · let x := commonInput lam C
    let cut := front.rounds x
    let zero : CCZ lam C := fun _ => 0
    let initial := (w zero (fun _ _ => 0)).2
    let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
    let E := originalRosterSelectedGraphSplit (V lam C) (D lam C) (Jobs lam C) Unit
    let cert (r : Row) (f : Factor) :=
      let path := originalRosterReadPath P (pub zero) (cut+1) (beforeCCZ.msgBound x)
        (adaptiveResourceHistory P (fun _ => disclosure) cut 1 r.1 initial) r.2.1 css
      let M := (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
        (adaptivePathKraus P (fun _ => disclosure) cut 1 r.1 initial * G.submatrix id E.symm) F
        (fourOriginalRosterPauliRow r.2.2.1) (Cuts lam C) (fun _ => 0)).1
      f.matches (front := front) reference bits base sourceRounds columns fault (‖η ()‖^2 * weight r.1 r.2.1 r.2.2.1) M r.2.2.2
    obtain ⟨cell,hCell,hOut⟩ := OriginalGraphFourStartSum.visibleRows (front := front) (Vfy := Vfy)
      (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks)
      lam C P bank retained offset (Ordering lam C offset reference) slots hDepth mass output cert start
    refine ⟨cell,fun r f hf => ?_,hOut⟩
    obtain ⟨hNonneg,hMass,hMatch⟩ := hCell r f hf
    exact ⟨hNonneg,hMass,css,s,F,w,pub,weight r.1 r.2.1 r.2.2.1,hLiteral,hBad,hMatch⟩

private def sourceRounds (b : ℕ) (family : ℕ → TargetCircuit → PublicSource) (suffix offset : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (reference : Str) :=
  let x := commonInput lam C
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length reference)
  2*rspAttemptCount p.calibration p.modes.length p.defect+1

private abbrev RankedReplay (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (rounds ambient : ℕ) (reference : Str) (keys : List Str) :=
  let x := commonInput lam C
  FourRosterReplay (V lam C) (D lam C) (protocolCoinPrecision (protocolScale lam C.encode.length))
    (physicalBase x).length ambient rounds (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
    (protocolPrivatePermutation lam C (offset x).length reference) (Jobs lam C)
    (protocolPreparationRunTapes lam C (offset x).length reference) keys

theorem originalGraphFourSourceRounds_eq (b : ℕ) (family : ℕ → TargetCircuit → PublicSource)
    (suffix offset : Str → Str) (lam : ℕ) (C : TargetCircuit) (left right : Str) :
    sourceRounds b family suffix offset lam C left = sourceRounds b family suffix offset lam C right := by
  let x := commonInput lam C
  let plans (tape : Str) := protocolRosterPlansFromTape lam C (offset x).length tape
  have h (tape : Str) := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length
    (plans tape) (protocolRosterPlansFromTape_geometry lam C (offset x).length tape)).2
  exact congrArg (fun n : ℕ => 2*n+1) ((h left).symm.trans (h right))

/-- All replaying key banks on the same disclosed ranked selection use the
same placed packets. -/
theorem originalGraphFourRankedReplay_place_eq (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (left right : OriginalRankedGraphCoins lam C)
    (background : (originalRankedGraphCodeOrderFiber lam C left).1 = (originalRankedGraphCodeOrderFiber lam C right).1)
    {rounds rounds' ambient : ℕ} {keys keys' : List Str}
    (L : RankedReplay lam C offset physicalBase rounds ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length left) keys)
    (R : RankedReplay lam C offset physicalBase rounds' ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length right) keys') :
    L.originalWirePlacement = R.originalWirePlacement := by
  exact preparationRosterWirePlacement_eq_of_publicSelection (V lam C) (D lam C) (physicalBase (commonInput lam C)).length
    ambient (Jobs lam C) _ rounds _ rounds' _ _ _ keys _ keys' L.rows R.rows L.fits R.fits L.keyCount R.keyCount
    (fun j => congrArg Prod.snd (originalRankedGraphCodeOrderFiber_pristineReveal lam C
      (offset (commonInput lam C)).length left right background j))

/-- The public Four command policy uses the same selected copy list on every
round of the ranked replay. -/
theorem originalGraphFourRankedReplay_selections (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (left right : OriginalRankedGraphCoins lam C)
    (background : (originalRankedGraphCodeOrderFiber lam C left).1 = (originalRankedGraphCodeOrderFiber lam C right).1)
    {rounds rounds' ambient : ℕ} {keys keys' : List Str}
    (L : RankedReplay lam C offset physicalBase rounds ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length left) keys)
    (R : RankedReplay lam C offset physicalBase rounds' ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length right) keys')
    (i : Fin (FourRosterReplay.rounds (Jobs lam C) (D lam C))) :
    (L.leaves i).selected = (R.leaves i).selected :=
  congrArg Prod.snd (originalRankedGraphCodeOrderFiber_pristineReveal lam C
    (offset (commonInput lam C)).length left right background (FourRosterReplay.job i))

/-- The visible ciphertext equation for two ranked replays of the same
public Four selection and original exceptional-copy ledger. -/
def OriginalGraphFourRankedReplayVisibleOuterEqSpec
    (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (left right : OriginalRankedGraphCoins lam C) : Prop :=
  ∀ (_background : (originalRankedGraphCodeOrderFiber lam C left).1 = (originalRankedGraphCodeOrderFiber lam C right).1)
    {rounds rounds' ambient : ℕ} (_hRounds : rounds = rounds') {keys keys' decoKeys : List Str}
    (L : RankedReplay lam C offset physicalBase rounds ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length left) keys)
    (R : RankedReplay lam C offset physicalBase rounds' ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length right) keys')
    (D₁ : RankedReplay lam C offset physicalBase rounds' ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length right) decoKeys)
    (P : Prover) (cut readCap decoCap deco count : ℕ) (past past' : Transcript) (_hLen : past.length = past'.length)
    (css css' : ∀ i, AddSubgroup (Word (Width lam C i))) (s s' : Fin (fourPreparationJobIndices (Jobs lam C)).length → ℂ)
    (F : FourOriginalRosterClear (D lam C) (Width lam C) (Pattern lam C) css s 0)
    (F' : FourOriginalRosterClear (D lam C) (Width lam C) (Pattern lam C) css' s' 0)
    (_hBad : ∀ i, (F i).bad = (F' i).bad) (G : Matrix (Qubits P.n) (Rows lam C → Bool) ℂ)
    (a : Path P cut 1) (r : Path P (cut+1) (Cuts lam C))
    (q : ∀ i : Fin (Cuts lam C), Key (3*fourOriginalRosterWidth (D lam C) (Width lam C) i.val)) (t : Path P deco count),
    let first := (offset (commonInput lam C)).length
    let disclosure (z : OriginalRankedGraphCoins lam C) :=
      (protocolPreparationReveal lam C first (protocolNativePristineRankedRosterTape lam C first z)).take decoCap
    L.originalGraphFourVisibleOuter L P cut readCap decoCap deco count past (disclosure left) css s F G a r q t =
      R.originalGraphFourVisibleOuter D₁ P cut readCap decoCap deco count past' (disclosure right) css' s' F' G a r q t

/-- A common disclosed ranked selection gives the same original Four
ciphertext at each visible reply, on all actual replaying key banks. -/
theorem originalGraphFourRankedReplay_visibleOuter_eq
    (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (left right : OriginalRankedGraphCoins lam C) :
    OriginalGraphFourRankedReplayVisibleOuterEqSpec lam C offset physicalBase left right := by
  intro background rounds rounds' ambient hRounds keys keys' decoKeys L R D₁ P cut readCap decoCap deco count past past' hLen
    css css' s s' F F' hBad G a r q t first disclosure
  let sameOuter (n : ℕ) : Prop :=
    ∀ (R : RankedReplay lam C offset physicalBase n ambient
        (protocolNativePristineRankedRosterTape lam C first right) keys')
      (D : RankedReplay lam C offset physicalBase n ambient
        (protocolNativePristineRankedRosterTape lam C first right) decoKeys),
      L.originalGraphFourVisibleOuter L P cut readCap decoCap deco count past (disclosure left) css s F G a r q t =
        R.originalGraphFourVisibleOuter D P cut readCap decoCap deco count past' (disclosure right) css' s' F' G a r q t
  have hSame : sameOuter rounds := by
    intro R₀ D₀
    have hDisclosure : disclosure left = disclosure right := congrArg (·.take decoCap)
      (originalRankedGraphCodeOrderFiber_pristineDisclosure lam C first left right background)
    have hOuter := originalGraphFourVisibleOuter_eq L R₀ D₀ P cut readCap decoCap deco count past past' (disclosure left) hLen
      (originalGraphFourRankedReplay_selections lam C offset physicalBase left right background L R₀)
      (originalGraphFourRankedReplay_place_eq lam C offset physicalBase left right background L D₀)
      css css' s s' F F' hBad G a r q t
    exact hOuter.trans (congrArg (fun msg =>
      R₀.originalGraphFourVisibleOuter D₀ P cut readCap decoCap deco count past' msg css' s' F' G a r q t) hDisclosure)
  exact (Eq.mp (congrArg sameOuter hRounds) hSame) R D₁


/-- An admitted Four row supplies its actual public path and the placement of
the decorated ciphertext, with the original exceptional-copy ledger. -/
def OriginalGraphFourVisiblePublishedSpec
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : Slots lam C) (observe : Observe lam C P)
    (columns : Cols lam C) (fault : Fault lam C) (fourFault : FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((Rows lam C → Bool) × Unit) ℂ) (row : OriginalGraphFourVisibleRow front lam C P)
    (cell : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) lam C P bank retained offset (Ordering lam C offset reference) slots) : Prop :=
  let x := commonInput lam C
  let cut := front.rounds x
  let rounds := sourceRounds b family suffix offset lam C reference
  let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
  OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase)
    (family := family) lam C P bank retained offset reference slots (protocolCoinPrecision (protocolScale lam C.encode.length))
    (physicalBase x).length rounds observe columns fault fourFault η G row cell →
  ∃ (css : ∀ j, AddSubgroup (Word (Width lam C j))) (s : Fin (fourPreparationJobIndices (Jobs lam C)).length → ℂ)
    (F : FourOriginalRosterClear (D lam C) (Width lam C) (Pattern lam C) css s 0)
    (past : Transcript) (keys keys' : List Str)
    (L : RankedReplay lam C offset physicalBase rounds (Pprep lam C).n reference keys)
    (R : RankedReplay lam C offset physicalBase rounds (Pprep lam C).n reference keys'),
    past.length = cut ∧ (∀ i l, (F i).bad l = fourFault i l.val) ∧ cell.boundary.layout.place = R.originalWirePlacement ∧
    cell.outer = L.originalGraphFourVisibleOuter R P cut (beforeCCZ.msgBound x) (Vfy.msgBound x)
      (cut+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C) past disclosure css s F
      (G.submatrix id (fun a => (a,()))) row.1 row.2.1 row.2.2.1 row.2.2.2

set_option maxHeartbeats 3000000 in
theorem originalGraphFourVisibleWitness_publish
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : Slots lam C) (observe : Observe lam C P)
    (columns : Cols lam C) (fault : Fault lam C) (fourFault : FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((Rows lam C → Bool) × Unit) ℂ) (row : OriginalGraphFourVisibleRow front lam C P)
    (cell : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) lam C P bank retained offset (Ordering lam C offset reference) slots) :
    OriginalGraphFourVisiblePublishedSpec (S := S) (b := b) (front := front) (suffix := suffix) (physicalBase := physicalBase)
      (family := family) lam C P bank retained offset reference slots observe columns fault fourFault η G row cell := by
  delta OriginalGraphFourVisiblePublishedSpec
  intro x cut rounds disclosure witness
  delta OriginalGraphFourVisibleWitness at witness
  obtain ⟨css,s,F,w,pub,coeff,hLiteral,hBad,matched⟩ := witness
  let zero : CCZ lam C := fun _ => 0
  let key : Leaves lam C := fun _ _ => 0
  let past := (w zero key).2
  obtain ⟨_,hLength,_,_,L,_,hPublic⟩ := hLiteral zero key
  delta OriginalGraphFourStartFactor.matches at matched
  obtain ⟨keys',R,hPlace,_,_,_,_,_,_,_,_,_,hOuter⟩ := matched
  refine ⟨css,s,F,past,_,keys',L,R,hLength,hBad,hPlace,?_⟩
  have hG : (G.submatrix id (fun a : Rows lam C → Bool => (a,()))).submatrix id
      (Prod.fst : ((Rows lam C → Bool) × Unit) → (Rows lam C → Bool)) = G := by
    ext a ⟨b,⟨⟩⟩
    rfl
  have hPub : L.originalRosterPublicNext (cut+1) = pub zero := hPublic
  let E := originalRosterSelectedGraphSplit (V lam C) (D lam C) (Jobs lam C) Unit
  let outer (next : Transcript → Str) :=
    let path := originalRosterReadPath P next (cut+1) (beforeCCZ.msgBound x)
      (adaptiveResourceHistory P (fun _ => disclosure) cut 1 row.1 past) row.2.1 css
    let M := (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
      (adaptivePathKraus P (fun _ => disclosure) cut 1 row.1 past * G.submatrix id E.symm) F
      (fourOriginalRosterPauliRow row.2.2.1) (Cuts lam C) (fun _ => 0)).1
    (adaptivePathKraus P (R.originalRosterPublicDecorationNext (Vfy.msgBound x))
      (cut+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C) row.2.2.2 [] *
      R.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) M).submatrix id R.originalRosterAfterFourCCZDecoration
  have hActual : cell.outer = outer (pub zero) := hOuter
  refine hActual.trans ((congrArg outer hPub.symm).trans ?_)
  unfold originalGraphFourVisibleOuter
  dsimp only
  rw [hG]
  rfl

/-- The actual start averages positive incoming densities, so projecting to
real accepted mass preserves its entire output. -/
theorem OriginalGraphFourStartFactor.read_real
    {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str}
    {order : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}
    (F : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots)
    (hDepth : 0 < D lam C) (o : Qubits (compiledTargetCircuit lam C).outW.length) :
    F.read hDepth o = ((F.read hDepth o).re : ℂ) := by
  have hReal (tape : Str) (history : Transcript) (ket : QState P.n) :
      (protocolNativeRetainedFourOutput Vfy lam C P (beforeCCZ.rounds (commonInput lam C)) tape history
        (amplitudeDensity ket) o).im = 0 := by
    let x := commonInput lam C
    let next (tr : Transcript) := (Vfy.next (Vfy.view x tape tr)).take (Vfy.msgBound x)
    let out (tr : Transcript) := (Vfy.output (Vfy.view x tape tr)).bind
      (fun s => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s))
    have h := nativeAcceptedOutput_positive_real P next out (beforeCCZ.rounds x)
      (Vfy.rounds x-beforeCCZ.rounds x) history (amplitudeDensity ket) (Matrix.posSemidef_vecMulVec_self_star ket) o
    simp only [protocolNativeRetainedFourOutput]
    exact (congrArg Complex.im h).trans (Complex.ofReal_im _)
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simp only [Complex.ofReal_im,OriginalGraphFourStartFactor.read,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
      ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,Complex.im_sum]
    rw [Finset.sum_eq_zero (fun p _ => hReal _ _ _),mul_zero]

end

end QSampVerif.HNTest.NativeMeasurement
