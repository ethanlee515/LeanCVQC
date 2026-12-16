import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighPrefixBudget
import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralFirstHighBudget

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (fresh : Fresh v lam ambient C)
variable (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (j : Roots R) (node : CCZTreeNode depth)
variable (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient) (pick : Pick)
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev clock := start+rank R j node*Rounds

/-- The literal next-boundary trace charge for one original raw reply
and its Pauli records, before the private order and code average. -/
def originalCCZForestLiteralHighCharge
    (raw : Path P (clock R start j node) Rounds) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) : ℝ :=
  let k := rank R j node
  let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
  let members := currentMember R state.member j node pick
  let Q := (R.rootAt j).layout
  let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members)
  let advance := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) members)
  let ξ := R.originalCCZForestExterior all state.retired blank
  let cmd := Q.originalCCZSelectedNodeNext node (members j) split tracks (clock R start j node) gates reports cap
  let fields := NativePacketPathFields.adaptive P cmd (clock R start j node) Rounds raw state.prior
  ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
    Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap fields q s d all advance ξ state.operator i l

/-- Integrate all genuine literal raw and Pauli labels at a fixed original
disclosure. The conditional clear weights can depend on the code. The
pointwise input already averages the current private order. -/
def OriginalCCZForestLiteralFirstHighSpec (bad : Fin 14) (H : Code v → Type*) [∀ π, Fintype (H π)]
    (weight : (π : Code v) → H π → ℝ)
    (mass : Path P (clock R start j node) Rounds → Mask v → Syn v × Syn v → OriginalDecoderPauliTape v →
      (π : Code v) → H π → ℝ) : Prop :=
  let k := rank R j node
  let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
  let members := currentMember R state.member j node pick
  let Q := (R.rootAt j).layout
  let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members)
  let advance := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) members)
  let ξ := R.originalCCZForestExterior all state.retired blank
  let cmd := Q.originalCCZSelectedNodeNext node (members j) split tracks (clock R start j node) gates reports cap
  let fields raw := NativePacketPathFields.adaptive P cmd (clock R start j node) Rounds raw state.prior
  (∀ π h, 0 ≤ weight π h) → (∀ π, (∑ h, weight π h) ≤ 1) →
  (∀ raw q s d π h, P.steps.length < clock R start j node+154 → mass raw q s d π h = 0) →
  (∀ raw q s d π h, mass raw q s d π h ≤ if originalNodeHighUnchecked v split bad q s d π then
    (Fintype.card Pick : ℝ)⁻¹ * ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
      Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap (fields raw) q s d all advance ξ state.operator i l
    else 0) →
  (Fintype.card (Code v) : ℝ)⁻¹ * (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass raw q s d π h) ≤
    (Fintype.card Pick : ℝ)⁻¹ * ((2/3 : ℝ)^(3^v) * R.originalCCZForestVisibleBudget P geom k state blank)

/-- The averaged positive first-high contribution at a disclosed original
member has its exact control-order cost and one trap-check factor. -/
theorem originalCCZForestLiteralFirstHigh_le (bad : Fin 14) (H : Code v → Type*) [∀ π, Fintype (H π)]
    (weight : (π : Code v) → H π → ℝ)
    (mass : Path P (clock R start j node) Rounds → Mask v → Syn v × Syn v → OriginalDecoderPauliTape v →
      (π : Code v) → H π → ℝ) :
    R.OriginalCCZForestLiteralFirstHighSpec B hJobs hRoster fresh hFresh split tracks start gates reports cap j node state blank pick
      bad H weight mass := by
  delta OriginalCCZForestLiteralFirstHighSpec
  intro k geom members Q all advance ξ cmd fields hWeight hSum hEmpty hMass
  let scale := (Fintype.card Pick : ℝ)
  have hScale : 0 < scale := by dsimp [scale]; positivity
  let mass' raw q s d π h := scale * mass raw q s d π h
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) members j node
  let outside := R.originalCCZForestPlaceOn geom J
  let replay := R.originalCCZReplayBlock B hJobs j
  have chart : replay.place = Q.place := replay.place_eq_of_roster Q
    ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt j).jobsEq)).trans (hRoster.trans (R.rootAt j).rosterEq.symm))
  have hb : replay.fullBankPlace node (members j) = Q.fullBankPlace node (members j) := by
    unfold fullBankPlace
    rw [chart]
  have ha : replay.originalNodeDecoderActivePlace node (members j) = Q.originalNodeDecoderActivePlace node (members j) := by
    unfold originalNodeDecoderActivePlace
    rw [chart]
  have ⟨hApart,hAll⟩ := R.originalCCZForestPlaceOn_cut B hJobs hRoster fresh hFresh members j node
  have ⟨hNext,hRetired⟩ := R.originalCCZForestPlaceOn_next B hJobs hRoster fresh hFresh members j node
  change Disjoint (Set.range (replay.fullBankPlace node (members j))) (Set.range outside) at hApart
  change Set.range all = Set.range (replay.fullBankPlace node (members j)) ∪ Set.range outside at hAll
  change Set.range advance = Set.range (replay.originalNodeDecoderActivePlace node (members j)) ∪ Set.range outside at hNext
  change ∀ z ∈ node.retiredNodePackets (members j), ∀ u, replay.place (z,u) ∉ Set.range advance at hRetired
  rw [hb] at hApart hAll
  rw [ha] at hNext
  rw [chart] at hRetired
  have hm (raw : Path P (clock R start j node) Rounds) q s d π h :
      mass' raw q s d π h ≤ if originalNodeHighUnchecked v split bad q s d π then
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap (fields raw) q s d all advance ξ state.operator i l
        else 0 := by
    have h := mul_le_mul_of_nonneg_left (hMass raw q s d π h) hScale.le
    by_cases hh : originalNodeHighUnchecked v split bad q s d π
    · simpa only [mass',scale,if_pos hh,← mul_assoc,mul_inv_cancel₀ hScale.ne',one_mul] using h
    · simpa only [mass',if_neg hh,mul_zero] using h
  have hBound := Q.originalNodeLiteralFirstHighBudget_le node (members j) split tracks P cmd
    (clock R start j node) cap state.prior all outside advance hApart hAll hNext hRetired ξ state.operator bad H
    weight mass' hWeight hSum (fun raw q s d π h hn => by simp only [mass',hEmpty raw q s d π h hn,mul_zero]) hm
  have hReference : refMass (R.originalCCZForestReference all state.retired blank) state.operator =
      R.originalCCZForestVisibleBudget P geom k state blank := by
    have hSlots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) k state.member members
      (currentMember_past R state.member j node pick)
    unfold originalCCZForestVisibleBudget
    exact congrArg (fun S => refMass (R.originalCCZForestReference (R.originalCCZForestPlaceOn geom S) state.retired blank)
      state.operator) hSlots.symm
  have hBound' : (Fintype.card (Code v) : ℝ)⁻¹ * (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass' raw q s d π h) ≤
      (2/3 : ℝ)^(3^v) * R.originalCCZForestVisibleBudget P geom k state blank := by
    exact hBound.trans_eq (congrArg ((2/3 : ℝ)^(3^v) * ·) hReference)
  have h := mul_le_mul_of_nonneg_left hBound' (inv_nonneg.mpr hScale.le)
  have hFactor : (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass' raw q s d π h) =
      scale * (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass raw q s d π h) := by
    simp only [mass',Finset.mul_sum,mul_left_comm]
  rw [hFactor,mul_left_comm ((Fintype.card (Code v) : ℝ)⁻¹) scale,
    ← mul_assoc,inv_mul_cancel₀ hScale.ne',one_mul] at h
  exact h

/-- The disclosed original members collectively cost one reference
budget. Each disclosed member already carries the matching private
current-order rate. -/
theorem originalCCZForestLiteralFirstHigh_allMembers_le (bad : Fin 14) (H : Code v → Type*) [∀ π, Fintype (H π)]
    (weight : (π : Code v) → H π → ℝ)
    (mass : Pick → Path P (clock R start j node) Rounds → Mask v → Syn v × Syn v → OriginalDecoderPauliTape v →
      (π : Code v) → H π → ℝ)
    (hWeight : ∀ π h, 0 ≤ weight π h) (hSum : ∀ π, (∑ h, weight π h) ≤ 1)
    (hEmpty : ∀ m raw q s d π h, P.steps.length < clock R start j node+154 → mass m raw q s d π h = 0)
    (hMass : ∀ m raw q s d π h, mass m raw q s d π h ≤ if originalNodeHighUnchecked v split bad q s d π then
      (Fintype.card Pick : ℝ)⁻¹ * R.originalCCZForestLiteralHighCharge B hJobs hRoster fresh hFresh
        split tracks start gates reports cap j node state blank m raw q s d
      else 0) :
    (Fintype.card (Code v) : ℝ)⁻¹ * (∑ m : Pick, ∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass m raw q s d π h) ≤
      (2/3 : ℝ)^(3^v) * R.originalCCZForestVisibleBudget P (R.originalCCZForestPlace B hJobs hRoster fresh hFresh)
        (rank R j node) state blank := by
  let value := (2/3 : ℝ)^(3^v) * R.originalCCZForestVisibleBudget P (R.originalCCZForestPlace B hJobs hRoster fresh hFresh)
    (rank R j node) state blank
  have hMember (m : Pick) := R.originalCCZForestLiteralFirstHigh_le B hJobs hRoster fresh hFresh
    split tracks start gates reports cap j node state blank m bad H weight (mass m) hWeight hSum (hEmpty m) (hMass m)
  have hCard : (Fintype.card Pick : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ∑ _ : Pick, (Fintype.card Pick : ℝ)⁻¹ * value := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ => hMember m
    _ = value := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc,mul_inv_cancel₀ hCard,one_mul]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
