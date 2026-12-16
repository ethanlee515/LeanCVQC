import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighBudget
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOrderWindow

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Order := Fin 14 → Fin 3 → Bool
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (fresh : Fresh v lam ambient C)
variable (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (j : Roots R) (node : CCZTreeNode depth)
variable (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient)
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev clock := start+rank R j node*Rounds
private abbrev Window := originalCCZForestOrderWindow (R.literalForestNodeEquiv (j,node)).isLt
private abbrev NodeRead (R : NativeCCZRun v depth ambient) (P : Prover) (start : ℕ) (j : Roots R) (node : CCZTreeNode depth)
    (H : Code v → Type*) := Order → Path P (clock R start j node) Rounds → Mask v → Syn v × Syn v → OriginalDecoderPauliTape v →
      (π : Code v) → H π → (Fin R.nodes → Order) → ℝ

private abbrev NodeLabels (R : NativeCCZRun v depth ambient) (P : Prover) (start : ℕ) (j : Roots R) (node : CCZTreeNode depth) :=
  Order × Path P (clock R start j node) Rounds × Mask v × (Syn v × Syn v) × OriginalDecoderPauliTape v

/-- The averaged stopped accepted read at one original visible prefix,
before summing over output strings. -/
def originalCCZForestHighPrefixRead {O : Type*} (H : Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : Code v) → H π → Fin (rank R j node) → Order)
    (actualWeight : (π : Code v) → H π → (Fin R.nodes → Order) → ℝ)
    (actual : (π : Code v) → H π → (Fin R.nodes → Order) → O → ℝ) (z : O) : ℝ :=
  let E := Window R j node
  (Fintype.card (Code v) : ℝ)⁻¹ * ∑ π : Code v,
    (Fintype.card (Fin R.nodes → Order) : ℝ)⁻¹ * ∑ a : Fin R.nodes → Order, ∑ h : H π,
      if (E a).1 = recover π h then actualWeight π h a * actual π h a z else 0

/-- The total accepted high mass at one original visible prefix,
averaged over the original uniform private code and order fields. -/
def originalCCZForestHighPrefixMass (H : Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : Code v) → H π → Fin (rank R j node) → Order)
    (actualWeight : (π : Code v) → H π → (Fin R.nodes → Order) → ℝ)
    (read : NodeRead R P start j node H) : ℝ :=
  let E := Window R j node
  (Fintype.card (Code v) : ℝ)⁻¹ * (∑ m : Order, ∑ raw, ∑ q, ∑ s, ∑ d, ∑ π : Code v,
    (Fintype.card (Fin R.nodes → Order) : ℝ)⁻¹ * ∑ a : Fin R.nodes → Order, ∑ h : H π,
      if (E a).1 = recover π h then actualWeight π h a * read m raw q s d π h a else 0)

/-- Summing actual outputs at the original stopped prefix is exactly
the raw and Pauli mass used by the physical high bound. -/
theorem originalCCZForestHighPrefixRead_total {O : Type*} [Fintype O] (H : Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : Code v) → H π → Fin (rank R j node) → Order)
    (actualWeight : (π : Code v) → H π → (Fin R.nodes → Order) → ℝ)
    (actual : (π : Code v) → H π → (Fin R.nodes → Order) → O → ℝ)
    (read : NodeRead R P start j node H)
    (hActual : ∀ π h a, (∑ z, actual π h a z) = ∑ m : Order, ∑ raw, ∑ q, ∑ s, ∑ d, read m raw q s d π h a) :
    (∑ z, R.originalCCZForestHighPrefixRead j node H recover actualWeight actual z) =
      R.originalCCZForestHighPrefixMass start j node H recover actualWeight read := by
  let E := Window R j node
  let D := NodeLabels R P start j node
  let U := Fin R.nodes → Order
  let codeAvg := (Fintype.card (Code v) : ℝ)⁻¹
  let orderAvg := (Fintype.card U : ℝ)⁻¹
  let f (π : Code v) (h : H π) (a : U) (t : D) := read t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 π h a
  let cell (π : Code v) (h : H π) (a : U) (t : D) :=
    if (E a).1 = recover π h then actualWeight π h a * f π h a t else 0
  have hRow (π : Code v) (h : H π) (a : U) :
      (∑ z : O, if (E a).1 = recover π h then actualWeight π h a * actual π h a z else 0) = ∑ t : D, cell π h a t := by
    by_cases hs : (E a).1 = recover π h
    · simp only [hs,if_true,cell,← Finset.mul_sum]
      apply congrArg (actualWeight π h a * ·)
      rw [hActual]
      simp only [D,NodeLabels,Fintype.sum_prod_type,f]
    · simp only [cell,if_neg hs,Finset.sum_const_zero]
  calc
    _ = codeAvg * ∑ π : Code v, orderAvg * ∑ a : U, ∑ h : H π, ∑ t : D, cell π h a t := by
      simp only [originalCCZForestHighPrefixRead,codeAvg,orderAvg,← Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
      apply congrArg (codeAvg * ·)
      apply congrArg (orderAvg * ·)
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
      exact Finset.sum_congr rfl fun h _ => hRow π h a
    _ = codeAvg * ∑ t : D, ∑ π : Code v, orderAvg * ∑ a : U, ∑ h : H π, cell π h a t := by
      apply congrArg (codeAvg * ·)
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
    _ = _ := by simp only [D,U,E,NodeLabels,Fintype.sum_prod_type,cell,f,codeAvg,orderAvg,originalCCZForestHighPrefixMass]

/-- The actual code- and order-dependent stopped terms at this one
visible prefix are all charged to its original physical reference.
The inherited clear weights use a common envelope inside each code,
and the earlier private orders are recovered before the current mean. -/
def OriginalCCZForestHighPrefixMassSpec (bad : Fin 14) (H : Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : Code v) → H π → Fin (rank R j node) → Order)
    (weight : (π : Code v) → H π → ℝ)
    (actualWeight : (π : Code v) → H π → (Fin R.nodes → Order) → ℝ)
    (read : NodeRead R P start j node H) : Prop :=
  let k := rank R j node
  let E := Window R j node
  let δ := (2/3 : ℝ)^(3^v)
  let rate := (Fintype.card Order : ℝ)⁻¹
  let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
  (∀ π h, 0 ≤ weight π h) → (∀ π, (∑ h, weight π h) ≤ 1) →
  (∀ π h a, actualWeight π h a ≤ weight π h) →
  (∀ m raw q s d π h a, 0 ≤ read m raw q s d π h a) →
  (∀ m raw q s d π h a, P.steps.length < clock R start j node+154 → read m raw q s d π h a = 0) →
  (∀ m raw q s d π h (f : Fin (R.nodes-(k+1)) → Order),
    rate * ∑ o : Order, read m raw q s d π h (E.symm (recover π h,o,f)) ≤
      if originalNodeHighUnchecked v split bad q s d π then
        rate * R.originalCCZForestLiteralHighCharge B hJobs hRoster fresh hFresh
          split tracks start gates reports cap j node state blank m raw q s d
      else 0) →
  originalCCZForestHighPrefixMass R start j node H recover actualWeight read ≤
    if clock R start j node+154 ≤ P.steps.length then rate^k * (δ * R.originalCCZForestVisibleBudget P geom k state blank) else 0

/-- Combine the original order window and the literal trap budget at a
visible prefix. Missing final Bell replies contribute zero. -/
theorem originalCCZForestHighPrefixMass_le (bad : Fin 14) (H : Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : Code v) → H π → Fin (rank R j node) → Order)
    (weight : (π : Code v) → H π → ℝ)
    (actualWeight : (π : Code v) → H π → (Fin R.nodes → Order) → ℝ)
    (read : NodeRead R P start j node H) :
    R.OriginalCCZForestHighPrefixMassSpec B hJobs hRoster fresh hFresh split tracks start gates reports cap j node state blank
      bad H recover weight actualWeight read := by
  delta OriginalCCZForestHighPrefixMassSpec
  intro k E δ rate geom hWeight hSum hDom hNonneg hEmpty hCurrent
  by_cases hLen : clock R start j node+154 ≤ P.steps.length
  · let charge (m : Order) (raw : Path P (clock R start j node) Rounds) (q : Mask v) (s : Syn v × Syn v)
        (d : OriginalDecoderPauliTape v) (π : Code v) :=
      if originalNodeHighUnchecked v split bad q s d π then
        rate * R.originalCCZForestLiteralHighCharge B hJobs hRoster fresh hFresh
          split tracks start gates reports cap j node state blank m raw q s d else 0
    let mass (m : Order) (raw : Path P (clock R start j node) Rounds) (q : Mask v) (s : Syn v × Syn v)
        (d : OriginalDecoderPauliTape v) (π : Code v) (_ : H π) := charge m raw q s d π
    have hCut (m : Order) (raw : Path P (clock R start j node) Rounds) (q : Mask v) (s : Syn v × Syn v)
        (d : OriginalDecoderPauliTape v) (π : Code v) :=
      originalCCZForestHighOrderEnvelope_le (R.literalForestNodeEquiv (j,node)).isLt (recover π) (weight π)
        (mass m raw q s d π) (actualWeight π) (read m raw q s d π) (hWeight π) (hDom π) (hNonneg m raw q s d π)
        (hCurrent m raw q s d π)
    have hLiteral := R.originalCCZForestLiteralFirstHigh_allMembers_le B hJobs hRoster fresh hFresh
      split tracks start gates reports cap j node state blank bad H weight mass hWeight hSum
      (fun _ _ _ _ _ _ _ hn => (Nat.not_lt_of_ge hLen hn).elim) (fun _ _ _ _ _ _ _ => le_rfl)
    rw [if_pos hLen]
    calc
      _ ≤ (Fintype.card (Code v) : ℝ)⁻¹ * (∑ m : Order, ∑ raw, ∑ q, ∑ s, ∑ d, ∑ π : Code v,
          rate^k * ∑ h : H π, weight π h * mass m raw q s d π h) := by
        unfold originalCCZForestHighPrefixMass
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun raw _ => Finset.sum_le_sum fun q _ =>
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun π _ => hCut m raw q s d π
      _ = rate^k * ((Fintype.card (Code v) : ℝ)⁻¹ * (∑ m : Order, ∑ raw, ∑ q, ∑ s, ∑ d, ∑ π : Code v,
          ∑ h : H π, weight π h * mass m raw q s d π h)) := by
        simp only [← Finset.mul_sum]
        rw [mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLiteral (by dsimp [rate]; positivity)
  · simp only [originalCCZForestHighPrefixMass,if_neg hLen,hEmpty _ _ _ _ _ _ _ _ (Nat.lt_of_not_ge hLen),mul_zero,ite_self,
      Finset.sum_const_zero,le_refl]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
