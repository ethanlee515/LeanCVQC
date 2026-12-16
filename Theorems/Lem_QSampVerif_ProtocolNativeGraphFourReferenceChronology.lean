import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterCleanDisclosure

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Width (jobs : List PreparationTreeKind) (v : ℕ) := originalRosterWidth jobs v
private abbrev Pattern (jobs : List PreparationTreeKind) (v : ℕ) (j : FourJobs jobs) :=
  jobs[originalRosterJobIndex jobs j].distillationOrientation v

/-- The public Four raw replies and Pauli labels preserve the
ciphertext reference when all clear branch gates are discarded. -/
theorem originalRosterPublicPaths_framedReference
    {v d : ℕ} {jobs : List PreparationTreeKind} {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (past : Transcript)
    (css : ∀ j : FourJobs jobs, AddSubgroup (Word (Width jobs v j))) (s : FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css s 0)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (Width jobs v) 0 × S) ℂ)
    (Ω : Matrix S S ℂ) :
    let width := Width jobs v
    let N := Cuts jobs d
    let Raw := Path P start N
    let Q := ∀ i : Fin N, Key (3*fourOriginalRosterWidth d width i.val)
    let path (r : Raw) := originalRosterReadPath P next start cap past r css
    let outer (r : Raw) (q : Q) := (fourOriginalRosterFramedHistory (path r).step (path r).msg
      (path r).raw (path r).select G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    (∑ r : Raw, ∑ q : Q, refMass (liveReference (FourOriginalRosterWords d width N) Ω) (outer r q)) =
      refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G := by
  intro width N Raw Q path outer
  let step k := nativePacketProverStep P (start+k)
  let E := nativePacketProverPathArray P start N
  let Rows := ∀ i : Fin N, Qubits (step i.val).outW.length
  let select k (_ : Transcript) (r : Qubits (step k).outW.length) :=
    originalRosterReplyWord (fourOriginalRosterWidth d width k) ((List.ofFn r).take cap)
  let tableOuter (raw : Rows) (q : Q) :=
    let tr := nativePacketTranscriptFromRows step next past (fourOriginalRosterRawRow raw)
    (fourOriginalRosterFramedHistory step (fun j => next (tr j)) (fourOriginalRosterRawRow raw)
      (fun j => select j (tr j)) G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
  have hOuter (a : Raw) (q : Q) : outer a q = tableOuter (E a) q := by
    let K (raw : ∀ k, Qubits (step k).outW.length) :=
      (fourOriginalRosterFramedHistory step (fun k => next (nativePacketTranscriptFromRows step next past raw k))
        raw (fun k => select k past) G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    exact congrArg K (originalRosterReadPath_rawRows P next start cap past a css)
  let f (r : Rows) := ∑ q : Q, refMass (liveReference (FourOriginalRosterWords d width N) Ω) (tableOuter r q)
  calc
    _ = ∑ a : Raw, f (E a) := Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun q _ => congrArg (refMass _) (hOuter a q)
    _ = ∑ r : Rows, f r := E.sum_comp f
    _ = _ := nativeFourOriginalRosterFramedRows_reference step next past select G F Ω N le_rfl

/-- The literal disclosure reply and the whole public Four chronology
keep the same budget on the unrestricted ciphertext reference. -/
theorem originalRosterDisclosure_framedReference
    {v d : ℕ} {jobs : List PreparationTreeKind} {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (disclosure : Str) (next : Transcript → Str) (cut cap : ℕ) (initial : Transcript)
    (css : ∀ j : FourJobs jobs, AddSubgroup (Word (Width jobs v j))) (s : FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css s 0)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (Width jobs v) 0 × S) ℂ)
    (Ω : Matrix S S ℂ) :
    let width := Width jobs v
    let N := Cuts jobs d
    let D := Path P cut 1
    let Raw := Path P (cut+1) N
    let Q := ∀ i : Fin N, Key (3*fourOriginalRosterWidth d width i.val)
    let A (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a initial
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a initial
    let path (a : D) (r : Raw) := originalRosterReadPath P next (cut+1) cap (past a) r css
    let outer (a : D) (r : Raw) (q : Q) := (fourOriginalRosterFramedHistory (path a r).step (path a r).msg
      (path a r).raw (path a r).select (A a*G) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    (∑ a : D, ∑ r : Raw, ∑ q : Q, refMass (liveReference (FourOriginalRosterWords d width N) Ω) (outer a r q)) =
      refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G := by
  intro width N D Raw Q A past path outer
  have hRow (a : D) : (∑ r : Raw, ∑ q : Q, refMass (liveReference (FourOriginalRosterWords d width N) Ω) (outer a r q)) =
      refMass (liveReference (FourOriginalRosterWords d width 0) Ω) (A a * G) :=
    originalRosterPublicPaths_framedReference P next (cut+1) cap (past a) css s F (A a*G) Ω
  rw [Finset.sum_congr rfl (fun a _ => hRow a)]
  exact adaptiveDisclosure_refMass P (fun _ => disclosure) cut initial _ G

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
