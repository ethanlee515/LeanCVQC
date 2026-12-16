import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourReferenceChronology
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourDecoratedOuter
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourReference
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCrossBound

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 11200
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
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZ (v d : ℕ) (jobs : List PreparationTreeKind) := OriginalRosterCCZRows v d jobs → Bool
private abbrev FourWords (v d : ℕ) (jobs : List PreparationTreeKind) :=
  FourOriginalRosterWords d (Width jobs v) (Cuts jobs d)

/-- The decoration budget of a single Four row is its uniform live
Four and CCZ reference with the original spectator attached. -/
theorem originalRosterCommonDecoration_refMass
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (cap start count : ℕ) (η : S → ℂ)
    (G : Matrix (Qubits P.n) (FourWords v d jobs × (CCZ v d jobs × S)) ℂ) :
    let L := R.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
    let decorated (a : Path P start count) :=
      (adaptivePathKraus P (R.originalRosterPublicDecorationNext cap) start count a [] *
        R.originalRosterAfterFourCCZOuter η G).submatrix id R.originalRosterAfterFourCCZDecoration
    (∑ a : Path P start count, refMass Ω (decorated a)) =
      refMass (liveReference (FourWords v d jobs) (liveReference (CCZ v d jobs) (amplitudeDensity η))) G := by
  intro L Ω decorated
  let A := OriginalRosterAfterFourCCZWords v d jobs
  let E := Equiv.prodAssoc (FourWords v d jobs) (CCZ v d jobs) S
  let Λ := liveReference (FourWords v d jobs) (liveReference (CCZ v d jobs) (amplitudeDensity η))
  have hRef : Λ.submatrix E E = liveReference A (amplitudeDensity η) :=
    mbqcLiveReference_regroup (Equiv.refl A) (amplitudeDensity η)
  calc
    _ = refMass Ω (R.originalRosterAfterFourCCZOuter η G) :=
      (originalGraphFour_decoratedOuter_common R R rfl P cap start count η G).2
    _ = refMass (liveReference A (amplitudeDensity η)) (G.submatrix id E) :=
      R.originalRosterAfterFourCCZOuter_refMass η G
    _ = _ := by
      rw [← hRef,refMass_reindex_columns,Matrix.submatrix_submatrix]
      have hId : E ∘ E.symm = id := funext E.apply_symm_apply
      rw [hId,Matrix.submatrix_id_id]

/-- The physical references at every original decoration reply add to
the selected input reference. Each visible Four row may use its own
authentic replay of the common decoration chart. -/
theorem originalRosterDisclosure_decorationBudget
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes : List Str}
    {S : Type*} [Fintype S] [DecidableEq S] (P : Prover)
    (disclosure : Str) (next : Transcript → Str) (cut readCap decoCap deco count : ℕ) (initial : Transcript)
    (css : ∀ j : FourJobs jobs, AddSubgroup (Word (Width jobs v j))) (s : FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css s 0)
    (η : S → ℂ) (G : Matrix (Qubits P.n) ((Rows v d jobs → Bool) × S) ℂ) :
    let N := Cuts jobs d
    let D := Path P cut 1
    let Raw := Path P (cut+1) N
    let Q := ∀ i : Fin N, Key (3*fourOriginalRosterWidth d (Width jobs v) i.val)
    ∀ (keys : D → Raw → Q → List Str)
      (R : ∀ a r q, FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes (keys a r q)),
    let E := originalRosterSelectedGraphSplit v d jobs S
    let A (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a initial
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a initial
    let path (a : D) (r : Raw) := originalRosterReadPath P next (cut+1) readCap (past a) r css
    let outer (a : D) (r : Raw) (q : Q) := (fourOriginalRosterFramedHistory (path a r).step (path a r).msg
      (path a r).raw (path a r).select (A a * G.submatrix id E.symm) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    let Ω (a : D) (r : Raw) (q : Q) :=
      let L := (R a r q).originalRosterAfterFourCCZPlacement
      L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
    let decorated (a : D) (r : Raw) (q : Q) (t : Path P deco count) :=
      (adaptivePathKraus P ((R a r q).originalRosterPublicDecorationNext decoCap) deco count t [] *
        (R a r q).originalRosterAfterFourCCZOuter η (outer a r q)).submatrix id
          (R a r q).originalRosterAfterFourCCZDecoration
    (∑ a : D, ∑ r : Raw, ∑ q : Q, ∑ t : Path P deco count, refMass (Ω a r q) (decorated a r q t)) =
      graphEffectiveCipherMass (G * ciphertextAuxAttach (Rows v d jobs → Bool) η) := by
  intro N D Raw Q keys R E A past path outer Ω decorated
  let Λ := liveReference (CCZ v d jobs) (amplitudeDensity η)
  calc
    _ = ∑ a : D, ∑ r : Raw, ∑ q : Q,
          refMass (liveReference (FourWords v d jobs) Λ) (outer a r q) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      exact (R a r q).originalRosterCommonDecoration_refMass P decoCap deco count η (outer a r q)
    _ = refMass (liveReference (FourOriginalRosterWords d (Width jobs v) 0) Λ) (G.submatrix id E.symm) :=
      originalRosterDisclosure_framedReference P disclosure next cut readCap initial css s F
        (G.submatrix id E.symm) Λ
    _ = refMass (liveReference (Rows v d jobs → Bool) (amplitudeDensity η)) G :=
      originalRosterSelectedGraphSplit_refMass (amplitudeDensity η) G
    _ = _ := (graphEffectiveCipherMass_attach G η).symm

private theorem originalRosterUnitSpectator_attach_smul {A O : Type*} [Fintype A] [DecidableEq A]
    (G : Matrix O A ℂ) (η : Unit → ℂ) :
    G.submatrix id (Prod.fst : A × Unit → A) * ciphertextAuxAttach A η = η () • G := by
  ext o a
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,ciphertextAuxAttach,Matrix.of_apply,
    Fintype.sum_prod_type,Fintype.sum_unique,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro b _ h
    simp [h]
  · simp

/-- A scalar from discarded clear coordinates scales the physical
ciphertext budget by its squared modulus. -/
theorem originalRosterUnitSpectator_mass {A O : Type*} [Fintype A] [DecidableEq A] [Fintype O]
    (G : Matrix O A ℂ) (η : Unit → ℂ) :
    graphEffectiveCipherMass
      (G.submatrix id (Prod.fst : A × Unit → A) * ciphertextAuxAttach A η) =
      ‖η ()‖ ^ 2 * graphEffectiveCipherMass G := by
  rw [originalRosterUnitSpectator_attach_smul]
  simp only [graphEffectiveCipherMass,ciphertextCoefficients,bornWeight,Matrix.smul_apply,
    smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
  ring

/-- The unit spectator changes no entry or reference normalization
when the discarded ciphertext has already been fixed. -/
theorem originalRosterUnitSpectator_attach {A O : Type*} [Fintype A] [DecidableEq A]
    (G : Matrix O A ℂ) :
    G.submatrix id (Prod.fst : A × Unit → A) * ciphertextAuxAttach A (fun _ : Unit => (1 : ℂ)) = G := by
  rw [originalRosterUnitSpectator_attach_smul,one_smul]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
