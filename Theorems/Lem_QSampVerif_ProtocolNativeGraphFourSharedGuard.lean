import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourSelectedPrefix
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPublicRows
import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZBasis
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalInternalCCZGeometry

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10700
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open FourRosterReplay Distillation
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup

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

private theorem originalFourPublicNext_length
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (start : ℕ) (u y : Transcript) (h : u.length = y.length) :
    R.originalRosterPublicNext start u = R.originalRosterPublicNext start y := by
  let atLength n :=
    if hn : n-start < FourRosterReplay.rounds jobs d then
      NativeProgramEncoding.evalProgram ambient gates reports (R.eval ⟨n-start,hn⟩) le_rfl
    else []
  exact congrArg atLength h

/-- The public Four command is common to all original authenticated
selected pad tables at any given transcript length. -/
private theorem originalFour_publicPolicy
    {S : QFHEScheme} {b : ℕ} {front Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {lam : ℕ} {C : TargetCircuit} {reference : Str}
    {w : CCZ lam C → Leaves lam C → Str × Transcript} {pub : CCZ lam C → Transcript → Str}
    (hSelected : ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub) :
    ∀ c k (u y : Transcript), u.length = y.length → pub c u = pub k y := by
  intro c k u y hy
  unfold ProtocolNativeGraphFourSelectedPrefixes at hSelected
  let l : Leaves lam C := fun _ _ => 0
  let start := front.rounds (commonInput lam C)+1
  let hL := (hSelected c l).2.2.2
  let hR := (hSelected k l).2.2.2
  let R := hL.choose
  let Q := hR.choose
  have hPubR : R.originalRosterPublicNext start = pub c := hL.choose_spec.2
  have hPubQ : Q.originalRosterPublicNext start = pub k := hR.choose_spec.2
  have hSame : R.originalRosterPublicNext start u = Q.originalRosterPublicNext start y :=
    (congrFun (R.originalRosterPublicNext_eq_of_recordedKeys Q start) u).trans
      (originalFourPublicNext_length Q start u y hy)
  exact (congrFun hPubR u).symm.trans (hSame.trans (congrFun hPubQ y))

/-- A selected source representative ends at the original graph
cut independently of its terminal pad assignment. -/
private theorem originalFour_cutLength
    {S : QFHEScheme} {b : ℕ} {front Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {lam : ℕ} {C : TargetCircuit} {reference : Str}
    {w : CCZ lam C → Leaves lam C → Str × Transcript} {pub : CCZ lam C → Transcript → Str}
    (hSelected : ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub) :
    ∀ c l, (w c l).2.length = front.rounds (commonInput lam C) := by
  intro c l
  exact (hSelected c l).2.1

/-- The original Four read path is shared across the selected source
pad assignments of a fixed raw disclosure and Four row. -/
def ProtocolNativeGraphFourSharedReadPaths (front beforeCCZ : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str) : Prop :=
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let jobs := Jobs lam C
    let width := originalRosterWidth jobs (V lam C)
    ∀ (css : ∀ i : FourJobs jobs, AddSubgroup (Word (width i)))
      (disclosure : Str) (a : Path P cut 1) (r : Path P start (Cuts jobs (D lam C)))
      (c k : CCZ lam C) (l m : Leaves lam C),
      let past (c : CCZ lam C) (l : Leaves lam C) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c l).2
      originalRosterReadPath (v := V lam C) (d := D lam C) (jobs := jobs) P (pub c) start
        (beforeCCZ.msgBound x) (past c l) r css =
      originalRosterReadPath (v := V lam C) (d := D lam C) (jobs := jobs) P (pub k) start
        (beforeCCZ.msgBound x) (past k m) r css

/-- All authentic selected graph pads have the same Four guard for
each fixed original raw disclosure and Four path. -/
theorem ProtocolNativeGraphFourSelectedPrefixes.readPath_eq
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str)
    (hSelected : ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub) :
    ProtocolNativeGraphFourSharedReadPaths front beforeCCZ lam C P w pub := by
  delta ProtocolNativeGraphFourSharedReadPaths
  intro x cut start jobs width css disclosure a r c k l m past
  have hLength : (w c l).2.length = (w k m).2.length :=
    (originalFour_cutLength hSelected c l).trans (originalFour_cutLength hSelected k m).symm
  have hHist : (past c l).length = (past k m).length :=
    (adaptiveResourceHistory_length P (fun _ => disclosure) cut 1 a (w c l).2).trans
      ((congrArg (·+1) hLength).trans (adaptiveResourceHistory_length P (fun _ => disclosure) cut 1 a (w k m).2).symm)
  exact originalRosterReadPath_eq_of_length (v := V lam C) (d := D lam C) (jobs := jobs)
    P (pub c) (pub k) start (beforeCCZ.msgBound x) (past c l) (past k m) r css hHist (originalFour_publicPolicy hSelected c k)

/-- The passing measured Four representatives exist simultaneously
at every unopened CCZ word for the same original raw row. -/
def ProtocolNativeGraphFourSharedAcceptance (front beforeCCZ : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str) : Prop :=
  let x := commonInput lam C
  let cut := front.rounds x
  let start := cut+1
  let jobs := Jobs lam C
  let d := D lam C
  let width := originalRosterWidth jobs (V lam C)
  let N := Cuts jobs d
  ∀ (css : ∀ i : FourJobs jobs, AddSubgroup (Word (width i)))
    (disclosure : Str) (a : Path P cut 1) (raw : Path P start N),
    let pass (c : CCZ lam C) :=
      let past := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2
      let path := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) past raw css
      ∃ measured, path.passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
    (∀ c, pass c) ∨ (∀ c, ¬ pass c)

theorem ProtocolNativeGraphFourSharedReadPaths.sharedAcceptance
    {front beforeCCZ : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {P : Prover}
    {w : CCZ lam C → Leaves lam C → Str × Transcript} {pub : CCZ lam C → Transcript → Str}
    (h : ProtocolNativeGraphFourSharedReadPaths front beforeCCZ lam C P w pub) :
    ProtocolNativeGraphFourSharedAcceptance front beforeCCZ lam C P w pub := by
  delta ProtocolNativeGraphFourSharedAcceptance
  intro x cut start jobs d width N css disclosure a raw pass
  let zero : CCZ lam C := fun _ => 0
  have atZero (c : CCZ lam C) : pass c = pass zero := by
    have eq := h css disclosure a raw c zero (fun _ _ => 0) (fun _ _ => 0)
    exact congrArg (fun path => ∃ measured, path.passes 0 N (fourOriginalRosterMeasuredEquiv width measured)) eq
  by_cases ok : pass zero
  · exact Or.inl (fun c => Eq.mpr (atZero c) ok)
  · exact Or.inr (fun c hc => ok (Eq.mp (atZero c) hc))

end

end QSampVerif.HNTest.NativeMeasurement
