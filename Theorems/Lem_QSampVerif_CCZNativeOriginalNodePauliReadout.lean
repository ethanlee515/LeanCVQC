import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeVisibleCells
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeClosedBell
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZLinearMass

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- A fixed original Pauli cell collects the selected clear refinements
at one literal node, including their exact output densities. -/
def originalNodePauliReadout {n : ℕ} {Y : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) (keep : Labels → Prop) : Y :=
  let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
  let Q := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
    (P.originalNodeEncoderOuter node member split tr F G)
  let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
  ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
    ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
      read (P.originalNodeOutsideBellSlice node member split tr π cap (originalNodeFieldSuffix F 143) raw b
        q y (w+s.1) decoded d records (originalPlacedTailReports v cap F) Q live ψ out) else 0

/-- A selected original node averaged on its independent next pad tape
is a sum over the same original Pauli cells, with zero if any original
native raw-width guard fails. -/
theorem originalNodeSelectedPauliReadout_eq {n : ℕ} {Y T : Type*} [Fintype T]
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : T → RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : T → QState ambient)
    (read : T → Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) (keep : Labels → Prop) :
    let U := ∀ i : Fin (14*10), nativeUseLayerGroupWidth v i ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw i)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    let B := ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take cap).length
    let avg (f : T → Y) := (Fintype.card T : ℂ)⁻¹ • ∑ t, f t
    (∑ b : Labels, if keep b then avg (fun t => read t
      (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G (live t) ψ (out t))) else 0) =
      if (U ∧ S) ∧ B then ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
        avg (fun t => P.originalNodePauliReadout node member split tr π cap F q s d G (live t) ψ (out t) (read t) keep)
      else 0 := by
  intro U S B avg
  let f (b : Labels) (t : T) := read t (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G (live t) ψ (out t))
  have hSum :
      (∑ b : Labels, if keep b then avg (f b) else 0) = avg (fun t => ∑ b, if keep b then f b t else 0) := by
    unfold avg
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : keep b <;> simp only [hb,if_true,if_false,Finset.sum_const_zero,smul_zero]
  refine hSum.trans ?_
  have hPoint (t : T) := P.originalNodePhysicalOutsideExpansion_grouped node member split tr π cap F G
    (live t) ψ (out t) (read t) keep
  let g (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) (t : T) :=
    P.originalNodePauliReadout node member split tr π cap F q s d G (live t) ψ (out t) (read t) keep
  change ∀ t : T, (∑ b : Labels, if keep b then f b t else 0) =
    if U ∧ S then ∑ q, ∑ s, ∑ d, g q s d t else 0 at hPoint
  simp only [hPoint]
  by_cases hUS : U ∧ S
  · simp only [hUS,if_true,true_and]
    by_cases hB : B
    · simp only [hB,if_true,avg]
      rw [Finset.sum_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm,Finset.smul_sum]
    · simp only [hB,if_false]
      have hz (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) (t : T) : g q s d t = 0 := by
        unfold g originalNodePauliReadout
        simp only [P.originalNodeOutsideBellSlice_eq_zero_of_width node member split tr π cap
          (originalNodeFieldSuffix F 143) _ _ _ _ _ _ _ _ _ _ _ _ _ hB,map_zero,ite_self,Finset.sum_const_zero]
      simp only [hz,avg,Finset.sum_const_zero,smul_zero]
  · simp only [hUS,if_false,false_and,avg,Finset.sum_const_zero,smul_zero]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
