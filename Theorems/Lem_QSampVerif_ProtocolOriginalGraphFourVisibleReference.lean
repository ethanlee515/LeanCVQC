import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourDecorationBudget

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12800
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Width (jobs : List PreparationTreeKind) (v : ℕ) := originalRosterWidth jobs v
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Pattern (jobs : List PreparationTreeKind) (v : ℕ) (j : FourJobs jobs) :=
  jobs[originalRosterJobIndex jobs j].distillationOrientation v
private abbrev Q (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ k : Fin (Cuts jobs d), Key (3*fourOriginalRosterWidth d (Width jobs v) k.val)

variable {v d bits base ambient sourceRounds gates reports : ℕ} {jobs : List PreparationTreeKind}
  {π π' π'' : Equiv.Perm (Fin (3*7^v))} {tapes tapes' tapes'' keys keys' keys'' : List Str}

/-- The outer ciphertext matrix of a visible original Four row, including its
disclosure reply, framed Four replies, and terminal decoration reply. -/
def originalGraphFourVisibleOuter
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (D : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (P : Prover) (cut readCap decoCap deco count : ℕ) (initial : Transcript) (disclosure : Str)
    (css : ∀ i : FourJobs jobs, AddSubgroup (Word (Width jobs v i))) (s : FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css s 0)
    (G : Matrix (Qubits P.n) (Rows v d jobs → Bool) ℂ)
    (a : Path P cut 1) (r : Path P (cut+1) (Cuts jobs d)) (q : Q v d jobs) (t : Path P deco count) :
    Matrix (Qubits P.n) (Qubits ambient) ℂ :=
  let E := originalRosterSelectedGraphSplit v d jobs Unit
  let past := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a initial
  let path := originalRosterReadPath P (R.originalRosterPublicNext (cut+1)) (cut+1) readCap past r css
  let K := adaptivePathKraus P (fun _ => disclosure) cut 1 a initial
  let M := (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
    (K * (G.submatrix id (Prod.fst : ((Rows v d jobs → Bool) × Unit) → (Rows v d jobs → Bool))).submatrix id E.symm)
    F (fourOriginalRosterPauliRow q) (Cuts jobs d) (fun _ => 0)).1
  (adaptivePathKraus P (D.originalRosterPublicDecorationNext decoCap) deco count t [] *
    D.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) M).submatrix id D.originalRosterAfterFourCCZDecoration

/-- A fixed visible Four row uses a common ciphertext operator on the
disclosed placement and exceptional-copy ledger. -/
theorem originalGraphFourVisibleOuter_eq
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (D : FourRosterReplay v d bits base ambient sourceRounds gates reports π'' jobs tapes'' keys'')
    (P : Prover) (cut readCap decoCap deco count : ℕ) (past past' : Transcript) (disclosure : Str)
    (hLen : past.length = past'.length)
    (hSelected : ∀ i : Fin (rounds jobs d), (L.leaves i).selected = (R.leaves i).selected)
    (hPlace : L.originalWirePlacement = D.originalWirePlacement)
    (css css' : ∀ i : FourJobs jobs, AddSubgroup (Word (Width jobs v i))) (s s' : FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css s 0)
    (F' : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css' s' 0)
    (hBad : ∀ i, (F i).bad = (F' i).bad)
    (G : Matrix (Qubits P.n) (Rows v d jobs → Bool) ℂ)
    (a : Path P cut 1) (r : Path P (cut+1) (Cuts jobs d)) (q : Q v d jobs) (t : Path P deco count) :
    L.originalGraphFourVisibleOuter L P cut readCap decoCap deco count past disclosure css s F G a r q t =
      R.originalGraphFourVisibleOuter D P cut readCap decoCap deco count past' disclosure css' s' F' G a r q t := by
  let E := originalRosterSelectedGraphSplit v d jobs Unit
  let G' := (G.submatrix id (Prod.fst : ((Rows v d jobs → Bool) × Unit) → (Rows v d jobs → Bool))).submatrix id E.symm
  let pad (T : Transcript) (R₁ : Transcript → Str) (css₁ : ∀ i : FourJobs jobs, AddSubgroup (Word (Width jobs v i))) :=
    originalRosterReadPath P R₁ (cut+1) readCap (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a T) r css₁
  let K (T : Transcript) := adaptivePathKraus P (fun _ => disclosure) cut 1 a T
  let l := pad past (L.originalRosterPublicNext (cut+1)) css
  let b := pad past' (R.originalRosterPublicNext (cut+1)) css'
  let M := (fourOriginalRosterFramedHistory l.step l.msg l.raw l.select (K past * G') F
    (fourOriginalRosterPauliRow q) (Cuts jobs d) (fun _ => 0)).1
  let N := (fourOriginalRosterFramedHistory b.step b.msg b.raw b.select (K past' * G') F'
    (fourOriginalRosterPauliRow q) (Cuts jobs d) (fun _ => 0)).1
  have hFrame : M = N := originalGraphFour_frameOuter_eq_of_publicSelection L R P cut readCap disclosure past past'
    hLen hSelected a r css css' s s' F F' hBad G' (fourOriginalRosterPauliRow q)
  change (adaptivePathKraus P (L.originalRosterPublicDecorationNext decoCap) deco count t [] *
    L.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) M).submatrix id L.originalRosterAfterFourCCZDecoration =
    (adaptivePathKraus P (D.originalRosterPublicDecorationNext decoCap) deco count t [] *
      D.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) N).submatrix id D.originalRosterAfterFourCCZDecoration
  rw [← hFrame]
  exact (originalGraphFour_decoratedOuter_common L D hPlace P decoCap deco count (fun _ : Unit => 1) M).1 t

/-- The common visible Four references exhaust the fixed selected graph
ciphertext's mass. -/
theorem originalGraphFourVisibleOuter_reference
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (P : Prover) (cut readCap decoCap deco count : ℕ) (past : Transcript) (disclosure : Str)
    (css : ∀ i : FourJobs jobs, AddSubgroup (Word (Width jobs v i))) (s : FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css s 0)
    (G : Matrix (Qubits P.n) (Rows v d jobs → Bool) ℂ) :
    let L := R.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
    (∑ a : Path P cut 1, ∑ r : Path P (cut+1) (Cuts jobs d), ∑ q : Q v d jobs, ∑ t : Path P deco count,
      refMass Ω (R.originalGraphFourVisibleOuter R P cut readCap decoCap deco count past disclosure css s F G a r q t)) =
      graphEffectiveCipherMass G := by
  intro L Ω
  have h := originalRosterDisclosure_decorationBudget P disclosure (R.originalRosterPublicNext (cut+1))
    cut readCap decoCap deco count past css s F (fun _ : Unit => 1)
    (G.submatrix id (Prod.fst : ((Rows v d jobs → Bool) × Unit) → (Rows v d jobs → Bool)))
    (fun _ _ _ => keys) (fun _ _ _ => R)
  rw [originalRosterUnitSpectator_attach] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
