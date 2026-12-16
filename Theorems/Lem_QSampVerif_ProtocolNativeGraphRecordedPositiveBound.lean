import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedTensorGeometry
import Theorems.Lem_QSampVerif_NativePhysicalCanonicalMarkedAnswers

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- A centered bound for each literal terminal pad average charges
the positive recorded read by its original effective ciphertext mass. -/
theorem recordedTensorRead_centered_of_padBudget {A J O Q S : Type*}
    [Fintype A] [Fintype J] [Fintype O] [Fintype Q] [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) ≃ Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1)
    (N : Matrix (Qubits P.n) Q ℂ) (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Pad := A → ZMod 2 × ZMod 2
    let Discard := Drop selected → Bool
    let D := {d : NativeFramedOutcomes r.width r.accepts 0 r.count // keep d}
    let G (z : Discard) := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
    let ψ (d : D) (a : Discard) (y : A → Bool) :=
      ∏ i : J, (u i).ofLp (r.decodedCopies d.val (copies i),
        fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
    let ket (pad : Pad) (d : D) (z a : Discard) :=
      G z *ᵥ (rowTensor (fun i => pauliX ^ (pad i).1.val * pauliZ ^ (pad i).2.val) *ᵥ ψ d a)
    let padMean (d : D) (a z : Discard) :=
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, observe pad (amplitudeDensity (ket pad d z a))
    (∀ d a z, acceptedL1 (centerAccepted target (padMean d a z)) ≤
      err * (bornWeight (ψ d a) * graphEffectiveCipherMass (G z))) →
    acceptedL1 (centerAccepted target (r.recordedTensorRead copies selected cipher keep observe (copywiseOuterProduct u u)
      (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))))) ≤
      err * graphEffectiveCipherMass N := by
  intro _ _ _ Pad Discard D G ψ ket padMean hPad
  let out (pad : Pad) (d : D) (z a : Discard) := observe pad (amplitudeDensity (ket pad d z a))
  let entered (d : D) (a z : Discard) := bornWeight (ψ d a) * graphEffectiveCipherMass (G z)
  have hMass := r.recordedTensorReference_le copies selected cipher keep u hu N entered (fun _ _ _ => le_rfl)
  have hOrder : (∑ pad : Pad, ∑ d : D, ∑ z : Discard, ∑ a : Discard, out pad d z a) =
      ∑ z : Discard, ∑ d : D, ∑ a : Discard, ∑ pad : Pad, out pad d z a := by
    calc
      _ = ∑ d : D, ∑ pad : Pad, ∑ z : Discard, ∑ a : Discard, out pad d z a := Finset.sum_comm
      _ = ∑ d : D, ∑ z : Discard, ∑ pad : Pad, ∑ a : Discard, out pad d z a :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ z : Discard, ∑ d : D, ∑ pad : Pad, ∑ a : Discard, out pad d z a := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
  have hGroup : graphTerminalPositiveRowSum selected observe ket =
      (Fintype.card Discard : ℂ)⁻¹ • ∑ z : Discard, ∑ d : D, ∑ a : Discard, padMean d a z := by
    change ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
      (∑ pad : Pad, ∑ d : D, ∑ z : Discard, ∑ a : Discard, out pad d z a) = _
    simp only [hOrder,padMean,out,Finset.smul_sum,smul_smul,
      mul_comm (Fintype.card Pad : ℂ)⁻¹ (Fintype.card Discard : ℂ)⁻¹]
  have hRead := r.recordedTensorRead_positiveRows copies selected cipher keep observe u N
  rw [hRead.trans hGroup]
  have hTerm (z : Discard) :
      acceptedL1 (centerAccepted target (∑ d : D, ∑ a : Discard, padMean d a z)) ≤
        err * ∑ d : D, ∑ a : Discard, entered d a z := by
    let val (i : D × Discard) := padMean i.1 i.2 z
    have hTri : acceptedL1 (centerAccepted target (∑ i : D × Discard, val i)) ≤
        ∑ i : D × Discard, acceptedL1 (centerAccepted target (val i)) := by
      simp only [map_sum,acceptedL1,Finset.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun o _ => norm_sum_le _ _
    have hWeighted := hTri.trans (Finset.sum_le_sum fun i _ => hPad i.1 i.2 z)
    simpa only [Fintype.sum_prod_type,val,entered,Finset.mul_sum] using hWeighted
  refine (nativePhysicalCentered_average_le target _ _ hTerm).trans ?_
  have hReference : (Fintype.card Discard : ℝ)⁻¹ *
      (∑ d : D, ∑ a : Discard, ∑ z : Discard, entered d a z) ≤ graphEffectiveCipherMass N := hMass
  have hSum : (∑ z : Discard, ∑ d : D, ∑ a : Discard, entered d a z) =
      ∑ d : D, ∑ a : Discard, ∑ z : Discard, entered d a z :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ => Finset.sum_comm)
  rw [← Finset.mul_sum,mul_left_comm,hSum]
  exact mul_le_mul_of_nonneg_left hReference hErr

/-- A sum over the kept strict graph records is the full decoded
word sum with the original graph and clear predicates inside it. -/
theorem decodedWords_sum_gated {M S : Type*} [AddCommMonoid M] [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (weight : MBQCOriginalDecodedWords r.width 0 r.count → M) :
    let _ : DecidablePred keep := Classical.decPred _
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    (∑ d : {d : NativeFramedOutcomes r.width r.accepts 0 r.count // keep d}, weight (strict d.val).val) =
      ∑ d : MBQCOriginalDecodedWords r.width 0 r.count,
        if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then weight d else 0 else 0 := by
  intro _ pass strict
  let Accepted := NativeFramedOutcomes r.width r.accepts 0 r.count
  let D := MBQCOriginalDecodedWords r.width 0 r.count
  let guarded (d : D) := if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then weight d else 0 else 0
  calc
    _ = ∑ d : Accepted, if keep d then weight (strict d).val else 0 := by
      rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
    _ = ∑ d : Accepted, guarded (strict d).val := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hPass : pass (strict d).val := (strict d).property
      simp only [guarded,dif_pos hPass,Subtype.eta,Equiv.symm_apply_apply]
    _ = ∑ d : D, if pass d then guarded d else 0 :=
      mbqcOriginalStrictRecord_sum r.width r.accepts 0 r.count guarded
    _ = _ := Finset.sum_congr rfl fun d _ => by
      by_cases hd : pass d
      · exact if_pos hd
      · simp only [guarded,if_neg hd,dif_neg hd]

/-- The positive tensor read sums over the full original decoded
word alphabet, with the exact graph and paired clear checks applied
inside the sum. -/
theorem recordedTensorRead_positiveRows_gated {A J O Q S : Type*}
    [Fintype A] [Fintype J] [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) → Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Pad := A → ZMod 2 × ZMod 2
    let Discard := Drop selected → Bool
    let D := MBQCOriginalDecodedWords r.width 0 r.count
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    let G (z : Discard) := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
    let ψ (d : D) (a : Discard) (y : A → Bool) :=
      ∏ i : J, (u i).ofLp (r.splitRecord d (copies i),
        fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
    let ket (pad : Pad) (d : D) (z a : Discard) :=
      G z *ᵥ (rowTensor (fun i => pauliX ^ (pad i).1.val * pauliZ ^ (pad i).2.val) *ᵥ ψ d a)
    r.recordedTensorRead copies selected cipher keep observe (copywiseOuterProduct u u)
      (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))) =
    ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
      ∑ pad : Pad, ∑ d : D, if hd : pass d then
        if keep (strict.symm ⟨d,hd⟩) then ∑ z : Discard, ∑ a : Discard, observe pad (amplitudeDensity (ket pad d z a))
        else 0
      else 0 := by
  intro _ _ _ Pad Discard D pass strict G ψ ket
  let Accepted := NativeFramedOutcomes r.width r.accepts 0 r.count
  let out (pad : Pad) (d : D) := ∑ z : Discard, ∑ a : Discard, observe pad (amplitudeDensity (ket pad d z a))
  let guarded (pad : Pad) (d : D) := if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then out pad d else 0 else 0
  refine (r.recordedTensorRead_positiveRows copies selected cipher keep observe u N).trans ?_
  change ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
    (∑ pad : Pad, ∑ d : {d : Accepted // keep d}, out pad (strict d.val).val) =
    ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) • (∑ pad : Pad, ∑ d : D, guarded pad d)
  apply congrArg (_ • ·)
  exact Finset.sum_congr rfl fun pad _ => r.decodedWords_sum_gated keep (out pad)

/-- Apply the recorded reference charge on the unrestricted graph
alphabet with the same two gates as the positive tensor read. -/
theorem recordedTensorReference_gated_le {A J Q S : Type*}
    [Fintype A] [Fintype J] [Fintype Q] [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) ≃ Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1)
    (N : Matrix (Qubits P.n) Q ℂ) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Discard := Drop selected → Bool
    let D := MBQCOriginalDecodedWords r.width 0 r.count
    let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
    let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
    let G (z : Discard) := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
    let ψ (d : D) (a : Discard) (y : A → Bool) :=
      ∏ i : J, (u i).ofLp (r.splitRecord d (copies i),
        fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
    let entered (d : D) (a z : Discard) := if hd : pass d then
      if keep (strict.symm ⟨d,hd⟩) then bornWeight (ψ d a) * graphEffectiveCipherMass (G z) else 0
      else 0
    (Fintype.card Discard : ℝ)⁻¹ * ∑ d : D, ∑ a : Discard, ∑ z : Discard, entered d a z ≤ graphEffectiveCipherMass N := by
  intro _ _ _ Discard D pass strict G ψ entered
  let Accepted := NativeFramedOutcomes r.width r.accepts 0 r.count
  let weight (d : D) := ∑ a : Discard, ∑ z : Discard, bornWeight (ψ d a) * graphEffectiveCipherMass (G z)
  have hGroup (d : D) : (∑ a : Discard, ∑ z : Discard, entered d a z) =
      if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then weight d else 0 else 0 := by
    by_cases hd : pass d
    · by_cases hk : keep (strict.symm ⟨d,hd⟩)
      · simp only [entered,dif_pos hd,if_pos hk,weight]
      · simp only [entered,dif_pos hd,if_neg hk,Finset.sum_const_zero]
    · simp only [entered,dif_neg hd,Finset.sum_const_zero]
  have hSum : (∑ d : D, ∑ a : Discard, ∑ z : Discard, entered d a z) =
      ∑ d : {d : Accepted // keep d}, weight (strict d.val).val :=
    (Finset.sum_congr rfl fun d _ => hGroup d).trans (r.decodedWords_sum_gated keep weight).symm
  rw [hSum]
  exact r.recordedTensorReference_le copies selected cipher keep u hu N
    (fun d a z => bornWeight (ψ (strict d.val).val a) * graphEffectiveCipherMass (G z)) (fun _ _ _ => le_rfl)

/-- The unrestricted private graph words have one common chronological
alphabet throughout the transported original roster charts. -/
theorem decodedWords_geometry {S : Type*} [Fintype S] [DecidableEq S]
    {P : Prover} {p q : List MBQCCopyPlan} {cap start : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) :
    MBQCOriginalDecodedWords r.width 0 r.count =
      MBQCOriginalDecodedWords (r.transport h).width 0 (r.transport h).count := by
  have hWidth : r.width = (r.transport h).width :=
    funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap
      (fun i => p[i].choice.mode) (fun i => q[i].choice.mode) (fun k => nativePacketProverStep P (start+k)))
  have hCount : r.count = (r.transport h).count :=
    congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  rw [hWidth,hCount]

/-- The centered bound for each common gated slice may be established
after the joint hidden mean. The reference budget is summed first on
each original roster, then averaged over the same hidden law. -/
theorem recordedGraphPositiveCentered_of_hiddenBudget {X D Z O : Type*}
    [Fintype X] [Fintype D] [Fintype Z] [Fintype O]
    (target : O → ℂ) (out : X → D → Z → O → ℂ) (weight : X → D → Z → ℝ)
    (err mass : ℝ) (hErr : 0 ≤ err) (hMass : 0 ≤ mass)
    (hBudget : ∀ x, (Fintype.card Z : ℝ)⁻¹ * ∑ d : D, ∑ z : Z, weight x d z ≤ mass)
    (hSlice : ∀ d z, acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, out x d z)) ≤
      err * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, weight x d z)) :
    acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ •
      ∑ x : X, (Fintype.card Z : ℂ)⁻¹ • ∑ d : D, ∑ z : Z, out x d z)) ≤ err * mass := by
  let mean (d : D) (z : Z) := (Fintype.card X : ℂ)⁻¹ • ∑ x : X, out x d z
  let budget (d : D) (z : Z) := (Fintype.card X : ℝ)⁻¹ * ∑ x : X, weight x d z
  have hRegroup : ((Fintype.card X : ℂ)⁻¹ •
        ∑ x : X, (Fintype.card Z : ℂ)⁻¹ • ∑ d : D, ∑ z : Z, out x d z) =
      (Fintype.card Z : ℂ)⁻¹ • ∑ z : Z, ∑ d : D, mean d z := by
    have hOrder : (∑ x : X, ∑ d : D, ∑ z : Z, out x d z) = ∑ z : Z, ∑ d : D, ∑ x : X, out x d z := by
      calc
        _ = ∑ d : D, ∑ x : X, ∑ z : Z, out x d z := Finset.sum_comm
        _ = ∑ d : D, ∑ z : Z, ∑ x : X, out x d z := Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    simp only [mean,← Finset.smul_sum,smul_smul,hOrder,
      mul_comm (Fintype.card X : ℂ)⁻¹ (Fintype.card Z : ℂ)⁻¹]
  have hCentered (z : Z) : acceptedL1 (centerAccepted target (∑ d : D, mean d z)) ≤
      err * ∑ d : D, budget d z := by
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum fun d _ => hSlice d z)
    simp only [map_sum,acceptedL1,Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun o _ => norm_sum_le _ _
  rw [hRegroup]
  refine (nativePhysicalCentered_average_le target (fun z => ∑ d : D, mean d z) _ hCentered).trans ?_
  have hOrder : (∑ z : Z, ∑ d : D, ∑ x : X, weight x d z) = ∑ x : X, ∑ d : D, ∑ z : Z, weight x d z := by
    calc
      _ = ∑ d : D, ∑ z : Z, ∑ x : X, weight x d z := Finset.sum_comm
      _ = ∑ d : D, ∑ x : X, ∑ z : Z, weight x d z := Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hRegroupBudget : (Fintype.card Z : ℝ)⁻¹ * (∑ z : Z, err * ∑ d : D, budget d z) =
      err * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, (Fintype.card Z : ℝ)⁻¹ * ∑ d : D, ∑ z : Z, weight x d z) := by
    simp only [budget,← Finset.mul_sum,hOrder]
    ring
  have hAverage : (Fintype.card X : ℝ)⁻¹ * (∑ _ : X, mass) ≤ mass := by
    by_cases hX : Fintype.card X = 0
    · simpa only [hX,Nat.cast_zero,inv_zero,zero_mul] using hMass
    · have hNonzero : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hX
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hNonzero,one_mul,le_rfl]
  rw [hRegroupBudget]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hAverage) hErr
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hBudget x) (by positivity)

end

end QSampVerif.MBQCOriginalRankedGraphRecord
