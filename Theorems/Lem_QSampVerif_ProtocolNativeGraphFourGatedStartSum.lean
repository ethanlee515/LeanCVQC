import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourGatedSlice

set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection
open TrapCode TriorthogonalCCZ FourRosterReplay RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation protocolPreparationRunTapes
  protocolPreparationFrontSetup ProtocolNativeOriginalGraphPadFamily OriginalGraphActualFourStartSum

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Selected (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : Selected v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

def ProtocolNativeOriginalGraphGatedStartSumSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {Ref J Q : Type*} [Fintype Ref] [DecidableEq Ref] [Fintype J]
    {base ambient sourceRounds gates reports bits K cap start : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (slots : Slots lam C) (hDepth : 0 < D lam C) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := V lam C
    let d := D lam C
    let jobs := Jobs lam C
    let π := protocolPrivatePermutation lam C (offset x).length reference
    let tapes := protocolPreparationRunTapes lam C (offset x).length reference
    let plans := preparationRosterPlans v d bits π jobs tapes
    let Ref' := (CCZRows v d jobs → Bool) × Unit
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length reference)
    let actualRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior Vfy Pprep (Ref := Ref')
      suffix offset physicalBase family lam C P reference →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    prior.rounds x = beforeCCZ.rounds x+protocolCCZDistillationRounds lam C →
    (∀ tape (tr : Transcript), tr.length < prior.rounds x →
      Vfy.next (Vfy.view x tape tr) = prior.next (prior.view x tape tr)) →
    ∀ (observe : (Selected v d jobs → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ((∀ p, observe p = 0) ∨
      ProtocolNativeOriginalGraphPadFamily S b front prior Vfy Pprep suffix offset physicalBase family lam C P reference observe) →
    ∀ (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
      (r : MBQCOriginalRankedGraphRecord P plans Ref cap start) (copies : J ≃ Fin plans.length)
      (cipher : (Rows plans → Bool) → Q) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
      (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
      (dec : MBQCOriginalDecodedWords r.width 0 r.count) (a z : Drop R.originalRosterTerminalByLeaf → Bool)
      (marks : Finset (Fin K)),
    marks.card ≤ 2*(8*μ) →
    (∀ j, R.originalRosterGraphHighEvent j marks r.pauli (μ^3) = false) →
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    let product := R.originalRosterGraphGatedSliceProduct r copies u dec a
    let selected := R.originalRosterTerminalByLeaf
    let G := (N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)).submatrix id
      (Prod.fst : ((Selected v d jobs → Bool) × Unit) → (Selected v d jobs → Bool))
    (∀ (hd : pass dec), keep (strict.symm ⟨dec,hd⟩) →
      ∀ l : PreparationRosterLeaf d jobs, l ∉ R.originalRosterGraphRecordBad marks r.pauli →
        ∃ c : ℂ, product.1 l.1 l.2 =
          c • (jobs[l.1.val]'l.1.isLt).plainResourceColumn v (R.originalJobSecret l.1) π) →
    OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
      (protocolCoinPrecision μ) (physicalBase x).length actualRounds observe product.1
      (R.originalRosterGraphCCZFault marks r.pauli) (R.originalRosterGraphFourFault marks r.pauli) product.2 G (r.recordedTensorGatedClearMass copies selected keep u dec a)
      (r.recordedTensorGatedSlice copies selected cipher keep observe u N dec a z).1

/-- The original gated source graph slice has zero output or enters
its exact physical original Four and CCZ start families. The original
local clear marginal bounds each decoration coefficient. -/
theorem protocolNativeOriginalGraph_gatedSlice_weightedStartSum
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {Ref J Q : Type*} [Fintype Ref] [DecidableEq Ref] [Fintype J]
    {base ambient sourceRounds gates reports bits K cap start : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) (slots : Slots lam C) (hDepth : 0 < D lam C)
    (hPhysical : ProtocolNativeOriginalGraphFourWeightedStartSumSpec (S := S) (b := b)
      (front := front) (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := Vfy) (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained)
      (family := family) (split := split) (tracks := tracks) lam C P reference slots hDepth) :
    ProtocolNativeOriginalGraphGatedStartSumSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (bank := bank) (retained := retained) (family := family) (split := split) (tracks := tracks) (Ref := Ref)
      (J := J) (Q := Q) (base := base) (ambient := ambient) (sourceRounds := sourceRounds)
      (gates := gates) (reports := reports) (bits := bits) (K := K) (cap := cap) (start := start) (keys := keys)
      lam C P reference slots hDepth := by
  unfold ProtocolNativeOriginalGraphGatedStartSumSpec
  intro x μ v d jobs π tapes plans Ref' setup actualRounds hFour hPrior hTarget hFrontPass hPriorPass hClock hNext observe hObserver
    R r copies cipher keep u N dec a z marks hMarks hLow pass strict product selected G hClean
  apply hObserver.elim
  · intro hObserverZero
    unfold OriginalGraphActualFourStartSum
    apply Or.inl
    simp only [MBQCOriginalRankedGraphRecord.recordedTensorGatedSlice,hObserverZero,LinearMap.zero_apply,
      Finset.sum_const_zero,smul_zero,ite_self,dite_eq_ite]
  · intro hObserved
    by_cases hd : pass dec
    · by_cases hk : keep (strict.symm ⟨dec,hd⟩)
      · have hRead := protocolNativeOriginalGraph_gatedSlice_fourUniform_onLow (S := S) (b := b) (front := front)
          (beforeCCZ := beforeCCZ) (prior := prior) (V := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset)
          (physicalBase := physicalBase) (family := family) lam C P reference hFour hPrior hTarget observe hObserved
          R r copies cipher keep u N dec a z marks hMarks hLow hd hk (hClean hd hk)
        have hMass := R.originalRosterGraphRecordedGatedSlice_clearMass r copies keep u dec a hd hk
        let fault := R.originalRosterGraphCCZFault marks r.pauli
        have hCCZ (i : Fin (cczRootJobIndices jobs).length) (l : Fin (14^d)) (hf : fault i l = false) :
            let j := originalCCZRosterJobIndex jobs i
            ∃ c : ℂ, product.1 j (originalCCZRosterLeafIndex d i l) =
              c • (jobs[j.val]'j.isLt).plainResourceColumn v ((secrets tapes).getD j.val false) π := by
          intro j
          have hSecret : (secrets tapes).getD j.val false = R.originalJobSecret j := by
            have hLength : (secrets tapes).length = jobs.length :=
              (List.length_map (fun w : Str => w.getD 0 false)).trans R.rows.symm
            exact List.getD_eq_getElem _ _ (hLength.symm ▸ j.isLt)
          rw [hSecret]
          exact R.originalRosterGraphCCZFault_clean marks r.pauli product.1 (hClean hd hk) i l hf
        have hResult := hPhysical hPrior hTarget hFrontPass hPriorPass hClock hNext observe product.1 fault
          product.2 G hCCZ (R.originalRosterGraphFourFault marks r.pauli) hRead.2
        have hTransport := congrArg₂ (fun (mass : ℝ) (output : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) =>
          OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
            (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
            (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
            (protocolCoinPrecision μ) (physicalBase x).length actualRounds observe product.1 fault
            (R.originalRosterGraphFourFault marks r.pauli) product.2 G mass output) hMass.symm hRead.1.symm
        exact hTransport.mp hResult
      · unfold OriginalGraphActualFourStartSum
        apply Or.inl
        have h := R.originalRosterGraphRecordedGatedSlice_product r copies cipher keep observe u N dec a z
        dsimp only at h
        refine h.trans ?_
        have hd' : mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count dec := hd
        have hk' : ¬ keep ((mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count).symm ⟨dec,hd'⟩) := hk
        exact (dif_pos hd').trans (if_neg hk')
    · unfold OriginalGraphActualFourStartSum
      apply Or.inl
      have h := R.originalRosterGraphRecordedGatedSlice_product r copies cipher keep observe u N dec a z
      dsimp only at h
      refine h.trans ?_
      exact dif_neg hd

end

end QSampVerif.HNTest.NativeMeasurement
