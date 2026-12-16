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

end

end QSampVerif.MBQCOriginalRankedGraphRecord
