import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonTerminalMean
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestWeightEnvelope

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 13200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection FourRosterReplay CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev Selector (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)

private theorem originalForestPublicTargetRead_scale {ambient lam : ℕ} {C : TargetCircuit}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (P : Prover) (hOut : C.outW.Nodup) (chart : TargetSelectedPhysicalInput (V lam C) lam C ambient)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0) ℂ)
    (start cap : ℕ) (common : Transcript) (k : TargetPhysicalSecrets (V lam C) lam C)
    (scale : ℂ) (z : Qubits C.outW.length) :
    originalForestPublicTargetRead P hOut chart G start cap common k scale z =
      scale * originalForestPublicTargetRead P hOut chart G start cap common k 1 z := by
  unfold originalForestPublicTargetRead
  dsimp only
  split <;> simp only [← Pi.smul_def,map_smul,one_smul,Pi.smul_apply,smul_eq_mul,mul_zero]

/-- The admitted terminal reads share one independent target law after
fixing the uniquely recovered private control tape of each strict
trajectory. Entries with no actual terminal reader contribute zero. -/
theorem originalForestTerminalHiddenMean_decompose {ambient lam : ℕ} {C : TargetCircuit}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (P : Prover) (hOut : C.outW.Nodup) (chart : TargetSelectedPhysicalInput (V lam C) lam C ambient)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0) ℂ)
    (start cap : ℕ) (common : Transcript) (aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (V lam C))))
    (hCount : 0 < (targetReadRounds lam C).length) (steps : ℕ)
    (H : Code (V lam C) → Type*) [∀ π, Fintype (H π)]
    (recovered : ∀ π, H π → Fin steps → Order)
    (envelope : ∀ π, H π → ℝ) (hEnvelope : ∀ π, ∑ a, envelope π a ≤ 1)
    (weight : (Fin steps → Order) → Selector lam C → ∀ π, H π → ℝ)
    (hWeight : ∀ o s π a, 0 ≤ weight o s π a ∧ weight o s π a ≤ envelope π a)
    (admitted : (Fin steps → Order) → Selector lam C → ∀ π, H π → Prop)
    (actual : (Fin steps → Order) → Selector lam C → ∀ π, H π → Qubits C.outW.length → ℂ)
    (hActual : ∀ o s π a z, actual o s π a z = if admitted o s π a then
      (Fintype.card (TargetPhysicalPadInput (V lam C) lam C) : ℂ)⁻¹ * ∑ p : TargetPhysicalPadInput (V lam C) lam C,
        originalForestPublicTargetRead P hOut chart G start cap common (π,s,p) 1 z else 0) :
    let Decoded := Fin steps → Order
    let S := Selector lam C
    let K := Code (V lam C)
    let budget := refMass (nativePacketUniformReference (targetChronologicalBasis (V lam C) lam C Unit hOut split tracks 0)) G
    let average (z : Qubits C.outW.length) :=
      (Fintype.card S : ℝ)⁻¹ * ((Fintype.card K : ℝ)⁻¹ * ∑ s : S, ∑ π : K,
        (Fintype.card Decoded : ℝ)⁻¹ * ∑ o : Decoded, ∑ a : H π,
          if o = recovered π a then weight o s π a * (actual o s π a z).re else 0)
    ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ average z = q * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^V lam C) * (((Fintype.card Order : ℝ)⁻¹)^steps * budget) := by
  intro Decoded S K budget average
  let c := ((Fintype.card Order : ℝ)⁻¹)^steps
  let Key := TargetPhysicalPadInput (V lam C) lam C
  let Sec := TargetPhysicalSecrets (V lam C) lam C
  let A (s : S) (π : K) (a : H π) := if admitted (recovered π a) s π a then weight (recovered π a) s π a else 0
  let W (s : S) (π : K) := ∑ a, A s π a
  have hW (s : S) (π : K) (a : H π) : 0 ≤ A s π a ∧ A s π a ≤ envelope π a := by
    unfold A
    split
    · exact hWeight _ _ _ _
    · exact ⟨le_rfl,((hWeight (recovered π a) s π a).1.trans (hWeight (recovered π a) s π a).2)⟩
  have hPos (s : S) (π : K) : 0 ≤ W s π := Finset.sum_nonneg fun a _ => (hW s π a).1
  have hUnit (s : S) (π : K) : W s π ≤ 1 := (Finset.sum_le_sum fun a _ => (hW s π a).2).trans (hEnvelope π)
  let read (k : Sec) (scale : ℂ) (z : Qubits C.outW.length) := originalForestPublicTargetRead P hOut chart G start cap common k scale z
  let perKey (s : S) (π : K) (z : Qubits C.outW.length) := (Fintype.card Key : ℝ)⁻¹ * ∑ p : Key, (read (π,s,p) 1 z).re
  have hHidden (s : S) (π : K) (z : Qubits C.outW.length) :
      (Fintype.card Decoded : ℝ)⁻¹ * (∑ o : Decoded, ∑ a : H π,
        if o = recovered π a then weight o s π a * (actual o s π a z).re else 0) = c * (W s π * perKey s π z) := by
    refine (NativeCCZRun.originalCCZForestTerminalControl_mean steps (recovered π)
      (fun o a => weight o s π a) (fun o a => (actual o s π a z).re)).trans (congrArg (c * ·) ?_)
    unfold W
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : admitted (recovered π a) s π a
    · have hy := congrArg Complex.re (hActual (recovered π a) s π a z)
      rw [if_pos ha] at hy
      simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum,read,perKey] at hy ⊢
      rw [hy,show A s π a = weight (recovered π a) s π a from if_pos ha]
    · rw [hActual,if_neg ha,Complex.zero_re,mul_zero,show A s π a = 0 from if_neg ha,zero_mul]
  let targetMean (z : Qubits C.outW.length) := ∑ k : Sec, (Fintype.card Sec : ℝ)⁻¹ * (read k (W k.2.1 k.1) z).re
  have hTarget (z : Qubits C.outW.length) : targetMean z = (Fintype.card S : ℝ)⁻¹ *
      ((Fintype.card K : ℝ)⁻¹ * ∑ s : S, ∑ π : K, W s π * perKey s π z) := by
    have hMean := targetPhysicalSecrets_uniform_sum (fun k : Sec => (read k (W k.2.1 k.1) z).re)
    have hr (s : S) (π : K) : (Fintype.card Key : ℝ)⁻¹ * ∑ p : Key, (read (π,s,p) (W s π) z).re = W s π * perKey s π z := by
      have hRow (p : Key) : (read (π,s,p) (W s π) z).re = W s π * (read (π,s,p) 1 z).re := by
        exact (congrArg Complex.re (originalForestPublicTargetRead_scale P hOut chart G start cap common (π,s,p) (W s π) z)).trans
          (Complex.re_ofReal_mul _ _)
      simp only [hRow,← Finset.mul_sum,perKey]
      ring
    change targetMean z = (Fintype.card K : ℝ)⁻¹ * ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, ∑ π : K,
      (Fintype.card Key : ℝ)⁻¹ * ∑ p : Key, (read (π,s,p) (W s π) z).re) at hMean
    rw [hMean]
    simp only [hr]
    ring
  have hAverage (z : Qubits C.outW.length) : average z = c * targetMean z := by
    simp only [average,hHidden,hTarget,← Finset.mul_sum]
    ring
  obtain ⟨q,hq,high,hLaw,hHigh⟩ := originalForestPublicTargetRead_decompose P hOut chart G start cap common aux hCount W hPos hUnit
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c*q,mul_nonneg hc hq,fun z => c*high z,fun z => ⟨mul_nonneg hc (hLaw z).1,?_⟩,?_⟩
  · rw [hAverage,show targetMean z = q * compiledTargetLaw lam C (some (List.ofFn z)) + high z from (hLaw z).2]
    ring
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hHigh hc).trans_eq (by ring)

end

end QSampVerif.HNTest.NativeMeasurement
