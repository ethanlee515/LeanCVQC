import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedGatedProduct
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourLow

set_option autoImplicit false
set_option maxHeartbeats 30000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection
open TrapCode TriorthogonalCCZ FourRosterReplay RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation protocolPreparationRunTapes

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Selected (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Pad (v d : ℕ) (jobs : List PreparationTreeKind) := Selected v d jobs → ZMod 2 × ZMod 2
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : Selected v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- A kept low graph slice enters the native Four average with the
same ciphertext, selected leaf columns and discarded spectator.
The selected-pad identity is pointwise in the original decoded and
discarded records. -/
theorem protocolNativeOriginalGraph_gatedSlice_fourUniform_onLow
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref J Q : Type*} [Fintype Ref] [DecidableEq Ref] [Fintype J]
    {base ambient sourceRounds gates reports bits K cap start : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := Jobs lam C
    let π := protocolPrivatePermutation lam C (offset x).length reference
    let tapes := protocolPreparationRunTapes lam C (offset x).length reference
    let plans := preparationRosterPlans v d bits π jobs tapes
    let Ref' := (CCZRows v d jobs → Bool) × Unit
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref')
      suffix offset physicalBase family lam C P reference →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (observe : Pad v d jobs → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference observe →
    ∀ (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
      (r : MBQCOriginalRankedGraphRecord P plans Ref cap start) (copies : J ≃ Fin plans.length)
      (cipher : (Rows plans → Bool) → Q) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
      (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
      (dec : MBQCOriginalDecodedWords r.width 0 r.count) (a z : Drop R.originalRosterTerminalByLeaf → Bool)
      (marks : Finset (Fin K)) (hMarks : marks.card ≤ 2*(8*μ)),
    (∀ j, R.originalRosterGraphHighEvent j marks r.pauli (μ^3) = false) →
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    ∀ (hd : pass dec), keep (strict.symm ⟨dec,hd⟩) →
    let product := R.originalRosterGraphGatedSliceProduct r copies u dec a
    let selected := R.originalRosterTerminalByLeaf
    let G := (N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)).submatrix id
      (Prod.fst : ((Selected v d jobs → Bool) × Unit) → (Selected v d jobs → Bool))
    (∀ a : PreparationRosterLeaf d jobs, a ∉ R.originalRosterGraphRecordBad marks r.pauli →
      ∃ c : ℂ, product.1 a.1 a.2 = c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) →
    ((r.recordedTensorGatedSlice copies selected cipher keep observe u N dec a z).1 =
      (Fintype.card (Pad v d jobs) : ℂ)⁻¹ • ∑ p : Pad v d jobs, observe p (amplitudeDensity (G *ᵥ
        (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterGraphColumnVector product.1 product.2)))) ∧
    OriginalGraphFourUniformResult (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) lam C P reference observe product.1 (R.originalRosterGraphFourFault marks r.pauli) product.2
        (1 : Matrix Unit Unit ℂ) G := by
  intro x μ v d jobs π tapes plans Ref' hFour hPrior hTarget observe hRep R r copies cipher keep u N dec a z
    marks hMarks hLow pass strict hd hk product selected G hClean
  refine ⟨?_,?_⟩
  · have hRead := R.originalRosterGraphRecordedGatedSlice_product r copies cipher keep observe u N dec a z
    change (r.recordedTensorGatedSlice copies selected cipher keep observe u N dec a z).1 =
      if hd : pass dec then
        if keep (strict.symm ⟨dec,hd⟩) then (Fintype.card (Pad v d jobs) : ℂ)⁻¹ •
          ∑ p : Pad v d jobs, observe p (amplitudeDensity (G *ᵥ
            (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterGraphColumnVector product.1 product.2)))
        else 0
      else 0 at hRead
    simpa only [dif_pos hd,if_pos hk] using hRead
  · exact protocolNativeOriginalGraph_fourUniform_onLow (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) (Ref := Unit) lam C P reference hFour hPrior hTarget observe hRep R marks r.pauli hMarks hLow
      product.1 product.2 1 G hClean

end

end QSampVerif.HNTest.NativeMeasurement
