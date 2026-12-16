import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12600
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix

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

end

end QSampVerif.HNTest.NativeMeasurement
