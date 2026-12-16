import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedPositiveBound
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedSelectionTransport

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

variable {A J O Q S : Type*} [Fintype A] [Fintype J] [Fintype S] [DecidableEq S]
  {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}

/-- The terminal pad mean and its reference charge for one unrestricted
graph word and one pair of discarded physical terminal words. -/
def recordedTensorGatedSlice
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) → Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
    (d : MBQCOriginalDecodedWords r.width 0 r.count) (a z : Drop selected → Bool) : (O → ℂ) × ℝ :=
  let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
  let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
  let Pad := A → ZMod 2 × ZMod 2
  let G := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
  let ψ (y : A → Bool) := ∏ i : J, (u i).ofLp (r.splitRecord d (copies i),
    fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
  let ket (pad : Pad) := G *ᵥ (rowTensor (fun i => pauliX ^ (pad i).1.val * pauliZ ^ (pad i).2.val) *ᵥ ψ)
  (if hd : pass d then
      if keep (strict.symm ⟨d,hd⟩) then (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, observe pad (amplitudeDensity (ket pad))
      else 0
    else 0,
    if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then bornWeight ψ * graphEffectiveCipherMass G else 0 else 0)

/-- The subprobability of one unrestricted decoded word and one
discarded clear word, with the same two gates as the physical read. -/
def recordedTensorGatedClearMass
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
    (d : MBQCOriginalDecodedWords r.width 0 r.count) (a : Drop selected → Bool) : ℝ :=
  let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
  let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
  let ψ (y : A → Bool) := ∏ i : J, (u i).ofLp (r.splitRecord d (copies i),
    fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
  if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then bornWeight ψ else 0 else 0

theorem recordedTensorGatedClearMass_nonneg
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
    (d : MBQCOriginalDecodedWords r.width 0 r.count) (a : Drop selected → Bool) :
    0 ≤ r.recordedTensorGatedClearMass copies selected keep u d a := by
  simp only [recordedTensorGatedClearMass]
  split
  · split
    · unfold bornWeight
      positivity
    · exact le_rfl
  · exact le_rfl

/-- The full decoded and discarded clear refinement is a
subprobability on each original roster. -/
theorem recordedTensorGatedClearMass_sum_le
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Discard := Drop selected → Bool
    let D := MBQCOriginalDecodedWords r.width 0 r.count
    (∑ d : D, ∑ a : Discard, r.recordedTensorGatedClearMass copies selected keep u d a) ≤ 1 := by
  intro _ _ _ Discard D
  let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
  let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
  let ψ (d : D) (a : Discard) (y : A → Bool) := ∏ i : J, (u i).ofLp (r.splitRecord d (copies i),
    fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
  let weight (d : D) := ∑ a : Discard, bornWeight (ψ d a)
  have hGroup (d : D) :
      (∑ a : Discard, r.recordedTensorGatedClearMass copies selected keep u d a) =
        if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then weight d else 0 else 0 := by
    change (∑ a : Discard, if hd : pass d then if keep (strict.symm ⟨d,hd⟩) then bornWeight (ψ d a) else 0 else 0) = _
    by_cases hd : pass d
    · by_cases hk : keep (strict.symm ⟨d,hd⟩)
      · simp only [dif_pos hd,if_pos hk,weight]
      · simp only [dif_pos hd,if_neg hk,Finset.sum_const_zero]
    · simp only [dif_neg hd,Finset.sum_const_zero]
  have hSum : (∑ d : D, ∑ a : Discard, r.recordedTensorGatedClearMass copies selected keep u d a) =
      ∑ d : {d : NativeFramedOutcomes r.width r.accepts 0 r.count // keep d}, weight (strict d.val).val :=
    (Finset.sum_congr rfl fun d _ => hGroup d).trans (r.decodedWords_sum_gated keep weight).symm
  rw [hSum]
  exact r.recordedTensorSelectedClear_mass_le copies selected keep u hu

/-- The same clear subprobability bound after carrying the private
words to their common hidden-fiber indices. -/
theorem recordedTensorGatedClearMass_reindexed_sum_le {D Z : Type*} [Fintype D] [Fintype Z]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1)
    (decoded : D ≃ MBQCOriginalDecodedWords r.width 0 r.count) (discarded : Z ≃ (Drop selected → Bool)) :
    (∑ d : D, ∑ a : Z, r.recordedTensorGatedClearMass copies selected keep u (decoded d) (discarded a)) ≤ 1 := by
  let _ : Fintype (Drop selected) := Fintype.ofFinite _
  let _ : DecidableEq (Drop selected) := Classical.decEq _
  let weight := r.recordedTensorGatedClearMass copies selected keep u
  calc
    _ = ∑ d : MBQCOriginalDecodedWords r.width 0 r.count, ∑ a : Z, weight d (discarded a) := decoded.sum_comp _
    _ = ∑ d : MBQCOriginalDecodedWords r.width 0 r.count, ∑ a : Drop selected → Bool, weight d a :=
      Finset.sum_congr rfl fun d _ => discarded.sum_comp (weight d)
    _ ≤ _ := r.recordedTensorGatedClearMass_sum_le copies selected keep u hu

omit [Fintype J] in
/-- Every local copy factor remains subnormalized in the exact
four-phase polarization of the two original graph arms. -/
theorem polarizedRecordedCopyVector_norm_le [DecidableEq J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (left right : MBQCOriginalRosterCoherentSide P.n p S 0) (leftFrame rightFrame : ℕ → Bool)
    (support : Finset J) (phase : support → Fin 4) (i : J) :
    let a (j : J) := r.copyVector columns leftFrame left (copies j)
    let b (j : J) := r.copyVector columns rightFrame right (copies j)
    ‖copywisePolarizedVector support a b phase i‖ ≤ 1 := by
  intro a b
  have ha : ‖a i‖ ≤ 1 := r.copyVector_norm_le columns leftFrame left (copies i)
  have hb : ‖b i‖ ≤ 1 := r.copyVector_norm_le columns rightFrame right (copies i)
  unfold copywisePolarizedVector
  by_cases hi : i ∈ support
  · rw [dif_pos hi]
    exact (vector_polarization (a i) (b i) ha hb).2 _
  · simpa only [dif_neg hi] using ha

/-- The reference of a fixed ciphertext slice is its effective
ciphertext mass multiplied by the gated clear subprobability. -/
theorem recordedTensorGatedSlice_weight
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) → Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
    (d : MBQCOriginalDecodedWords r.width 0 r.count) (a z : Drop selected → Bool) :
    (r.recordedTensorGatedSlice copies selected cipher keep observe u N d a z).2 =
      r.recordedTensorGatedClearMass copies selected keep u d a *
        graphEffectiveCipherMass (N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)) := by
  let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
  let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
  by_cases hd : pass d
  · by_cases hk : keep (strict.symm ⟨d,hd⟩)
    · simp only [recordedTensorGatedSlice,recordedTensorGatedClearMass,pass,strict,dif_pos hd,if_pos hk]
    · simp only [recordedTensorGatedSlice,recordedTensorGatedClearMass,pass,strict,dif_pos hd,if_neg hk,zero_mul]
  · simp only [recordedTensorGatedSlice,recordedTensorGatedClearMass,pass,dif_neg hd,zero_mul]

private theorem gatedPadMean_comm {Pad D Discard M : Type*} [Fintype Pad] [Fintype D] [Fintype Discard]
    [AddCommMonoid M] [Module ℂ M] (pass : D → Prop) (keep : ∀ d, pass d → Prop)
    (out : Pad → D → Discard → Discard → M) :
    ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
      (∑ pad : Pad, ∑ d : D, if hd : pass d then
        if keep d hd then ∑ z : Discard, ∑ a : Discard, out pad d z a else 0
        else 0) =
    (Fintype.card Discard : ℂ)⁻¹ • (∑ d : D, ∑ a : Discard, ∑ z : Discard, if hd : pass d then
      if keep d hd then (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, out pad d z a else 0
      else 0) := by
  let row (pad : Pad) (d : D) (z a : Discard) :=
    if hd : pass d then if keep d hd then out pad d z a else 0 else 0
  have hGate (pad : Pad) (d : D) :
      (if hd : pass d then if keep d hd then ∑ z : Discard, ∑ a : Discard, out pad d z a
        else 0 else 0) = ∑ z : Discard, ∑ a : Discard, row pad d z a := by
    by_cases hd : pass d
    · by_cases hk : keep d hd
      · simp only [row,dif_pos hd,if_pos hk]
      · simp only [row,dif_pos hd,if_neg hk,Finset.sum_const_zero]
    · simp only [row,dif_neg hd,Finset.sum_const_zero]
  have hSlice (d : D) (a z : Discard) :
      (if hd : pass d then if keep d hd then (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, out pad d z a else 0 else 0) =
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, row pad d z a := by
    by_cases hd : pass d
    · by_cases hk : keep d hd
      · simp only [row,dif_pos hd,if_pos hk]
      · simp only [row,dif_pos hd,if_neg hk,Finset.sum_const_zero,smul_zero]
    · simp only [row,dif_neg hd,Finset.sum_const_zero,smul_zero]
  have hOrder :
      (∑ pad : Pad, ∑ d : D, ∑ z : Discard, ∑ a : Discard, row pad d z a) =
      ∑ d : D, ∑ a : Discard, ∑ z : Discard, ∑ pad : Pad, row pad d z a := by
    calc
      _ = ∑ d : D, ∑ pad : Pad, ∑ z : Discard, ∑ a : Discard, row pad d z a := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun d _ => by
        calc
          _ = ∑ pad : Pad, ∑ a : Discard, ∑ z : Discard, row pad d z a :=
            Finset.sum_congr rfl fun pad _ => Finset.sum_comm
          _ = ∑ a : Discard, ∑ pad : Pad, ∑ z : Discard, row pad d z a := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  simp only [hGate,hSlice,hOrder,← Finset.smul_sum,smul_smul,
    mul_comm (Fintype.card Pad : ℂ)⁻¹ (Fintype.card Discard : ℂ)⁻¹]

/-- Regroup the exact positive read as the sum of its terminal pad means. -/
theorem recordedTensorRead_eq_gatedSlices
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) → Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Discard := Drop selected → Bool
    let D := MBQCOriginalDecodedWords r.width 0 r.count
    r.recordedTensorRead copies selected cipher keep observe (copywiseOuterProduct u u)
      (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))) =
    (Fintype.card Discard : ℂ)⁻¹ • ∑ d : D, ∑ a : Discard, ∑ z : Discard,
      (r.recordedTensorGatedSlice copies selected cipher keep observe u N d a z).1 := by
  intro _ _ _ Discard D
  let Pad := A → ZMod 2 × ZMod 2
  let pass := mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count
  let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count
  let G (z : Discard) := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
  let ψ (d : D) (a : Discard) (y : A → Bool) := ∏ i : J, (u i).ofLp (r.splitRecord d (copies i),
    fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
  let ket (pad : Pad) (d : D) (z a : Discard) :=
    G z *ᵥ (rowTensor (fun i => pauliX ^ (pad i).1.val * pauliZ ^ (pad i).2.val) *ᵥ ψ d a)
  let out (pad : Pad) (d : D) (z a : Discard) := observe pad (amplitudeDensity (ket pad d z a))
  exact (r.recordedTensorRead_positiveRows_gated copies selected cipher keep observe u N).trans
    (gatedPadMean_comm pass (fun d hd => keep (strict.symm ⟨d,hd⟩)) out)

/-- The slice weights charge the same recorded physical reference. -/
theorem recordedTensorGatedSlice_reference_le [Fintype Q]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) ≃ Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1)
    (N : Matrix (Qubits P.n) Q ℂ) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Discard := Drop selected → Bool
    let D := MBQCOriginalDecodedWords r.width 0 r.count
    (Fintype.card Discard : ℝ)⁻¹ * ∑ d : D, ∑ a : Discard, ∑ z : Discard,
      (r.recordedTensorGatedSlice copies selected cipher keep observe u N d a z).2 ≤ graphEffectiveCipherMass N := by
  intro _ _ _ Discard D
  exact r.recordedTensorReference_gated_le copies selected cipher keep u hu N

private theorem sum_reindexSlices {D D' Z Z' M : Type*}
    [Fintype D] [Fintype D'] [Fintype Z] [Fintype Z'] [AddCommMonoid M]
    (decoded : D ≃ D') (discarded : Z ≃ Z') (row : D' → Z' → Z' → M) :
    (∑ d : D, ∑ a : Z, ∑ z : Z, row (decoded d) (discarded a) (discarded z)) =
      ∑ d : D', ∑ a : Z', ∑ z : Z', row d a z := by
  calc
    _ = ∑ d : D', ∑ a : Z, ∑ z : Z, row d (discarded a) (discarded z) := decoded.sum_comp _
    _ = _ := Finset.sum_congr rfl fun d _ => by
      calc
        _ = ∑ a : Z', ∑ z : Z, row d a (discarded z) := discarded.sum_comp _
        _ = _ := Finset.sum_congr rfl fun a _ => discarded.sum_comp _

/-- Reindex the full graph word and both discarded words before
summing the literal terminal pad means. -/
theorem recordedTensorRead_eq_reindexedGatedSlices {D Z : Type*} [Fintype D] [Fintype Z]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) → Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
    (decoded : D ≃ MBQCOriginalDecodedWords r.width 0 r.count) (discarded : Z ≃ (Drop selected → Bool)) :
    r.recordedTensorRead copies selected cipher keep observe (copywiseOuterProduct u u)
      (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))) =
    (Fintype.card Z : ℂ)⁻¹ • ∑ d : D, ∑ a : Z, ∑ z : Z,
      (r.recordedTensorGatedSlice copies selected cipher keep observe u N (decoded d) (discarded a) (discarded z)).1 := by
  let _ : Fintype (Drop selected) := Fintype.ofFinite _
  let _ : DecidableEq (Drop selected) := Classical.decEq _
  have hCard := Fintype.card_congr discarded
  refine (r.recordedTensorRead_eq_gatedSlices copies selected cipher keep observe u N).trans ?_
  rw [hCard]
  exact congrArg (_ • ·)
    (sum_reindexSlices decoded discarded (fun d a z => (r.recordedTensorGatedSlice copies selected cipher keep observe u N d a z).1)).symm

/-- Bound the literal transported tensor read after the joint hidden
mean on the common unrestricted graph words and discarded rows. -/
theorem transportedRecordedTensorRead_centered_of_hiddenSlices {X : Type*} [Fintype X] [Fintype O]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (plans : X → List MBQCCopyPlan)
    (geometry : ∀ x, p.map MBQCCopyPlan.dimensions = (plans x).map MBQCCopyPlan.dimensions)
    (selectedMaster : A ↪ Rows p) (selected : ∀ x, A ↪ Rows (plans x))
    (hSelected : ∀ x a, mbqcOriginalRosterGeometryRows (geometry x) (selectedMaster a) = selected x a)
    (keep : ∀ x, let R := r.transport (geometry x); NativeFramedOutcomes R.width R.accepts 0 R.count → Prop)
    (observe : X → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ (x : X) (i : Fin p.length), EuclideanSpace ℂ ((r.transport (geometry x)).RecordedCopyBasis
      (mbqcOriginalRosterGeometryCopies (geometry x) i)))
    (hu : ∀ x i, ‖u x i‖ ≤ 1) (N : Matrix (Qubits P.n) (Rows p → Bool) ℂ)
    (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err) :
    let _ : Fintype (Drop selectedMaster) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selectedMaster) := Classical.decEq _
    let Discard := Drop selectedMaster → Bool
    let D := MBQCOriginalDecodedWords r.width 0 r.count
    let record (x : X) := r.transport (geometry x)
    let copies (x : X) := mbqcOriginalRosterGeometryCopies (geometry x)
    let rows (x : X) := mbqcOriginalRosterGeometryRows (geometry x)
    let cipher (x : X) := (Equiv.arrowCongr (rows x) (Equiv.refl Bool)).symm
    let decoded (x : X) := Equiv.cast (r.decodedWords_geometry (geometry x))
    let discarded (x : X) := mbqcOriginalTerminalDiscardedWordsEquiv (rows x) selectedMaster (selected x) (hSelected x)
    let slice (x : X) (d : D) (a z : Discard) := (record x).recordedTensorGatedSlice (copies x) (selected x)
      (cipher x) (keep x) (observe x) (u x) N (decoded x d) (discarded x a) (discarded x z)
    (∀ d a z, acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, (slice x d a z).1)) ≤
      err * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, (slice x d a z).2)) →
    let read (x : X) := (record x).recordedTensorRead (copies x) (selected x) (cipher x) (keep x) (observe x)
      (copywiseOuterProduct (u x) (u x)) (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N)))
    acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, read x)) ≤ err * graphEffectiveCipherMass N := by
  intro _ _ Discard D record copies rows cipher decoded discarded slice hSlice read
  let localSlice (x : X) :=
    (record x).recordedTensorGatedSlice (copies x) (selected x) (cipher x) (keep x) (observe x) (u x) N
  have hRead (x : X) : read x = (Fintype.card Discard : ℂ)⁻¹ • ∑ d : D, ∑ a : Discard, ∑ z : Discard, (slice x d a z).1 := by
    exact (record x).recordedTensorRead_eq_reindexedGatedSlices (copies x) (selected x) (cipher x) (keep x) (observe x)
      (u x) N (decoded x) (discarded x)
  have hBudget (x : X) : (Fintype.card Discard : ℝ)⁻¹ * (∑ d : D, ∑ a : Discard, ∑ z : Discard, (slice x d a z).2) ≤
      graphEffectiveCipherMass N := by
    let _ : Fintype (Drop (selected x)) := Fintype.ofFinite _
    let _ : DecidableEq (Drop (selected x)) := Classical.decEq _
    have hCard : Fintype.card Discard = Fintype.card (Drop (selected x) → Bool) :=
      Fintype.card_congr (discarded x)
    have hSum := sum_reindexSlices (decoded x) (discarded x) (fun d a z => (localSlice x d a z).2)
    change (Fintype.card Discard : ℝ)⁻¹ * (∑ d : D, ∑ a : Discard, ∑ z : Discard,
      (localSlice x (decoded x d) (discarded x a) (discarded x z)).2) ≤ _
    rw [hCard,hSum]
    exact (record x).recordedTensorGatedSlice_reference_le (copies x) (selected x) (cipher x)
      (keep x) (observe x) (u x) (hu x) N
  have hNonneg : 0 ≤ graphEffectiveCipherMass N := by
    unfold graphEffectiveCipherMass bornWeight
    positivity
  have h := recordedGraphPositiveCentered_of_hiddenBudget target
    (fun x (b : D × Discard) z => (slice x b.1 b.2 z).1)
    (fun x (b : D × Discard) z => (slice x b.1 b.2 z).2)
    err (graphEffectiveCipherMass N) hErr hNonneg
    (fun x => by simpa only [Fintype.sum_prod_type] using hBudget x)
    (fun b z => hSlice b.1 b.2 z)
  simpa only [Fintype.sum_prod_type,← hRead] using h

/-- Keep the entire decoded and clear subprobability inside the hidden
physical estimate for each fixed discarded ciphertext word. The
outer charge is the exact mean of the common master ciphertext slices. -/
theorem transportedRecordedTensorRead_centered_of_hiddenCipherSlices {X : Type*} [Fintype X] [Fintype O]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (plans : X → List MBQCCopyPlan)
    (geometry : ∀ x, p.map MBQCCopyPlan.dimensions = (plans x).map MBQCCopyPlan.dimensions)
    (selectedMaster : A ↪ Rows p) (selected : ∀ x, A ↪ Rows (plans x))
    (hSelected : ∀ x a, mbqcOriginalRosterGeometryRows (geometry x) (selectedMaster a) = selected x a)
    (keep : ∀ x, let R := r.transport (geometry x); NativeFramedOutcomes R.width R.accepts 0 R.count → Prop)
    (observe : X → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ (x : X) (i : Fin p.length), EuclideanSpace ℂ ((r.transport (geometry x)).RecordedCopyBasis
      (mbqcOriginalRosterGeometryCopies (geometry x) i)))
    (N : Matrix (Qubits P.n) (Rows p → Bool) ℂ) (target : O → ℂ) (err : ℝ) :
    let _ : Fintype (Drop selectedMaster) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selectedMaster) := Classical.decEq _
    let Discard := Drop selectedMaster → Bool
    let D := MBQCOriginalDecodedWords r.width 0 r.count
    let record (x : X) := r.transport (geometry x)
    let copies (x : X) := mbqcOriginalRosterGeometryCopies (geometry x)
    let rows (x : X) := mbqcOriginalRosterGeometryRows (geometry x)
    let cipher (x : X) := (Equiv.arrowCongr (rows x) (Equiv.refl Bool)).symm
    let decoded (x : X) := Equiv.cast (r.decodedWords_geometry (geometry x))
    let discarded (x : X) := mbqcOriginalTerminalDiscardedWordsEquiv (rows x) selectedMaster (selected x) (hSelected x)
    let G (z : Discard) := N.submatrix id (mbqcOriginalTerminalMergedWord selectedMaster z)
    let slice (x : X) (d : D) (a z : Discard) := (record x).recordedTensorGatedSlice (copies x) (selected x)
      (cipher x) (keep x) (observe x) (u x) N (decoded x d) (discarded x a) (discarded x z)
    (∀ z, acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, ∑ d : D, ∑ a : Discard, (slice x d a z).1)) ≤
      err * graphEffectiveCipherMass (G z)) →
    let read (x : X) := (record x).recordedTensorRead (copies x) (selected x) (cipher x) (keep x) (observe x)
      (copywiseOuterProduct (u x) (u x)) (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N)))
    acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, read x)) ≤ err * graphEffectiveCipherMass N := by
  intro _ _ Discard D record copies rows cipher decoded discarded G slice hSlice read
  let mean (z : Discard) := (Fintype.card X : ℂ)⁻¹ • ∑ x : X, ∑ d : D, ∑ a : Discard, (slice x d a z).1
  have hRead (x : X) : read x = (Fintype.card Discard : ℂ)⁻¹ • ∑ d : D, ∑ a : Discard, ∑ z : Discard, (slice x d a z).1 :=
    (record x).recordedTensorRead_eq_reindexedGatedSlices (copies x) (selected x) (cipher x) (keep x) (observe x)
      (u x) N (decoded x) (discarded x)
  have hOrder :
      (∑ x : X, ∑ d : D, ∑ a : Discard, ∑ z : Discard, (slice x d a z).1) =
      ∑ z : Discard, ∑ x : X, ∑ d : D, ∑ a : Discard, (slice x d a z).1 := by
    calc
      _ = ∑ x : X, ∑ d : D, ∑ z : Discard, ∑ a : Discard, (slice x d a z).1 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ x : X, ∑ z : Discard, ∑ d : D, ∑ a : Discard, (slice x d a z).1 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hMean : ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, read x) = (Fintype.card Discard : ℂ)⁻¹ • ∑ z : Discard, mean z := by
    simp only [hRead,mean,← Finset.smul_sum,smul_smul,hOrder,
      mul_comm (Fintype.card X : ℂ)⁻¹ (Fintype.card Discard : ℂ)⁻¹]
  have hMass : (Fintype.card Discard : ℝ)⁻¹ * ∑ z : Discard, graphEffectiveCipherMass (G z) = graphEffectiveCipherMass N :=
    recordedTerminalCipherSlices_mass selectedMaster (Equiv.refl _) N
  rw [hMean]
  refine (nativePhysicalCentered_average_le target mean (fun z => err * graphEffectiveCipherMass (G z)) hSlice).trans (le_of_eq ?_)
  rw [← Finset.mul_sum,mul_left_comm,hMass]

end

end QSampVerif.MBQCOriginalRankedGraphRecord
