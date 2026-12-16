import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonTelescope
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestStoppedTransport
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonCentered

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Pick
private abbrev Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev Prefix (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (V lam C) P (start beforeCCZ lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
variable (B : TargetAcceptedLayout (V lam C) (D lam C) (Pprep lam C).n lam C)
variable (hRoster : B.roster = R.roster)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

variable (slots : Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (fallback : RegisterBasis (V lam C) 3 → ℂ)
variable (H : Code (V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear R) (weight : ∀ π, H π → ℝ)
variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other B.place slots initial H)
variable (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))

private abbrev g (lam : ℕ) (C : TargetCircuit) := protocolFourGateSlots lam C
private abbrev r (lam : ℕ) (C : TargetCircuit) := protocolFourReportSlots lam C
private abbrev cap (Vfy : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := Vfy.msgBound (commonInput lam C)
private abbrev geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
private abbrev visible (k : ℕ) (p : Prefix beforeCCZ lam C P k) :=
  R.originalCCZForestVisibleState split tracks (start beforeCCZ lam C) (g lam C) (r lam C) (cap Vfy lam C) leaf initial k p
private abbrev codeRun (π : Code (V lam C)) := R.withSecrets π R.orders R.orderLength
private abbrev initialCode (π : Code (V lam C)) := initial.rebase (T := codeRun R π) rfl
private abbrev Hidden (π : Code (V lam C)) (k : ℕ) (p : Prefix beforeCCZ lam C P k) :=
  (codeRun R π).OriginalCCZForestHiddenPrefix split tracks (start beforeCCZ lam C) (g lam C) (r lam C) (cap Vfy lam C)
    leaf (initialCode R initial π) π (H π) k p

/-- At each common visible prefix the coupled stopped read is positive
and has the physical high bound of that cut. -/
def OriginalForestCoupledStoppedSpec : Prop :=
  (∀ π, (∀ h, 0 ≤ weight π h) ∧ ∑ h, weight π h ≤ 1) →
  (∀ π h, (codeRun R π).OriginalCCZForestClearInvariant leaf 0 (base π h)) →
  nativePlainMass fallback = 1 →
  (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
    (R.originalCCZTreePrefix 0 i) (initial.retired i)) →
  (∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
  SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn (geom R B hRoster hJobs fresh hFresh)
    (R.originalCCZForestSlots lam C 0 initial.member))) blank →
  ∀ (k : ℕ), k < R.nodes → ∀ p : Prefix beforeCCZ lam C P k,
    let stopped := originalForestCoupledStopped R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family k p
    (∀ o, 0 ≤ stopped o) ∧
    (∑ o, stopped o) ≤
      if start beforeCCZ lam C+k*cczDistillationNodeRounds+154 ≤ P.steps.length then
        ((Fintype.card Pick : ℝ)⁻¹)^k * ((2/3 : ℝ)^(3^V lam C) *
          R.originalCCZForestVisibleBudget P (geom R B hRoster hJobs fresh hFresh) k
            (visible (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial k p) blank)
      else 0

/-- The literal first-high estimate applies to the actual coupled
histories with the uniquely recovered earlier control word. -/
theorem originalForestCoupledStopped_bound :
    OriginalForestCoupledStoppedSpec R B hRoster hJobs hLength other slots spec leaf initial fresh blank fallback H base weight family hFresh := by
  delta OriginalForestCoupledStoppedSpec
  intro hWeight hBase hFallback hRetired hBlank hBlankCut k hk
  have hAll (x : Fin R.nodes) : ∀ p : Prefix beforeCCZ lam C P x.val,
      let stopped := originalForestCoupledStopped R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family x.val p
      (∀ o, 0 ≤ stopped o) ∧
      (∑ o, stopped o) ≤
        if start beforeCCZ lam C+x.val*cczDistillationNodeRounds+154 ≤ P.steps.length then
          ((Fintype.card Pick : ℝ)⁻¹)^x.val * ((2/3 : ℝ)^(3^V lam C) *
            R.originalCCZForestVisibleBudget P (geom R B hRoster hJobs fresh hFresh) x.val
              (visible (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial x.val p) blank)
        else 0 := by
    obtain ⟨⟨j,node⟩,rfl⟩ := R.literalForestNodeEquiv.surjective x
    intro p stopped
    let st := start beforeCCZ lam C
    let gates := g lam C
    let reports := r lam C
    let bound := cap Vfy lam C
    let chart := geom R B hRoster hJobs fresh hFresh
    let k := (R.literalForestNodeEquiv (j,node)).val
    let cut := (R.literalForestNodeEquiv (j,node)).isLt
    let state := visible (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial k p
    let Z (π : Code (V lam C)) := Hidden (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial H π k p
    let _ : ∀ π, Fintype (Z π) := fun π => inferInstanceAs (Fintype (Hidden (Vfy := Vfy) (split := split)
      (tracks := tracks) R leaf initial H π k p))
    let recover (π : Code (V lam C)) (z : Z π) (i : Fin k) :=
      (originalNodeSelectedOrderEquiv ((codeRun R π).originalCCZForestHiddenLabels split tracks st gates reports bound
        leaf (initialCode R initial π) (H π) k p z i)).symm (originalCCZForestDisclosedOrders st k p i)
    let mass (π : Code (V lam C)) (z : Z π) :=
      (codeRun R π).originalCCZForestHiddenWeight split tracks st gates reports bound leaf (initialCode R initial π)
        (H π) (base π) (weight π) fallback k p z
    let clear (π : Code (V lam C)) (z : Z π) :=
      (codeRun R π).originalCCZForestHiddenClear split tracks st gates reports bound leaf (initialCode R initial π)
        π (H π) (base π) fallback k p z
    let selected (s : Target lam C) (π : Code (V lam C)) (z : Z π) (a : Control R) :=
      let word := originalForestCommonOrderWord R hJobs s other a
      let len : word.length = R.roster.length := List.length_ofFn.trans hLength
      let h := (codeRun R π).originalCCZForestHiddenInitial split tracks st gates reports bound leaf (initialCode R initial π)
        (H π) k p z
      originalForestActualFamily_on_common R B.place (fun i g => s (i,g)) slots spec leaf initial π word len
        (family π a s h) k p
    let row (s : Target lam C) (o : Output lam C) :=
      originalForestCommonStopped R B hJobs hLength fresh slots spec s other state j node Z (selected s) recover (fun π z _ => mass π z)
        clear blank leaf o
    have hMass (π : Code (V lam C)) : (∀ z, 0 ≤ mass π z) ∧ ∑ z, mass π z ≤ 1 :=
      (codeRun R π).originalCCZForestHiddenWeight_subprobability split tracks st gates reports bound leaf (initialCode R initial π)
        (H π) (base π) (hBase π) (weight π) (hWeight π) fallback hFallback k cut.le p
    have hClear (π : Code (V lam C)) (z : Z π) : (codeRun R π).OriginalCCZForestClearInvariant leaf k (clear π z) :=
      (codeRun R π).originalCCZForestHiddenClear_invariant split tracks st gates reports bound leaf (initialCode R initial π)
        (H π) (base π) (hBase π) fallback hFallback k cut.le p z
    obtain ⟨hRet,hBlankAt⟩ := R.originalCCZForestVisibleState_supported split tracks st gates reports bound leaf initial chart blank
      hRetired hBlankCut k cut.le p
    have hPos (s : Target lam C) (o : Output lam C) : 0 ≤ row s o :=
      originalForestCommonStopped_nonneg R B hJobs hLength fresh slots spec s other state j node Z (selected s)
        recover (fun π z _ => mass π z) clear blank leaf (fun π z _ => (hMass π).1 z) o
    let limit :=
      if st+k*cczDistillationNodeRounds+154 ≤ P.steps.length then
        ((Fintype.card Pick : ℝ)⁻¹)^k * ((2/3 : ℝ)^(3^V lam C) * R.originalCCZForestVisibleBudget P chart k state blank)
      else 0
    have hBound (s : Target lam C) : (∑ o, row s o) ≤ limit :=
      originalForestCommonStopped_le R B hJobs hRoster hLength fresh hFresh slots spec s other state j node Z
        (selected s) recover mass (fun π z _ => mass π z) clear blank leaf hMass (fun _ _ _ => le_rfl) hClear hRet hBlank hBlankAt
    have hRows (o : Output lam C) :
        stopped o = (Fintype.card (Target lam C) : ℝ)⁻¹ * ∑ s, row s o := by
      unfold stopped originalForestCoupledStopped originalForestCoupledMean
      apply congrArg ((Fintype.card (Target lam C) : ℝ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold row originalForestCommonStopped originalCCZForestHighPrefixRead
      dsimp only
      apply congrArg ((Fintype.card (Code (V lam C)) : ℝ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun π _ => ?_
      apply congrArg ((Fintype.card (Control R) : ℝ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun a _ => ?_
      have hw : (originalCCZForestOrderWindow cut a).1 = fun i : Fin k => a ⟨i.val,i.isLt.trans cut⟩ :=
        funext (originalCCZForestOrderWindow_past cut a)
      rw [hw]
      have hStopped := originalForestStoppedPrefixTransport R hJobs hLength B.place slots spec leaf initial π a s other
        (H π) (base π) (weight π) (family π a s) fallback fresh blank j node p o
      simp only [originalForestCoupledKeyStopped,originalForestCoupledGuardedWeight,originalForestCoupledSource,ite_mul,zero_mul]
      exact hStopped
    constructor
    · intro o
      rw [hRows]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => hPos s o)
    · change (∑ o, stopped o) ≤ limit
      simp only [hRows,← Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ ≤ (Fintype.card (Target lam C) : ℝ)⁻¹ * ∑ _s : Target lam C, limit :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hBound s) (by positivity)
        _ = limit := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (show (Fintype.card (Target lam C) : ℝ) ≠ 0 from by positivity), one_mul]
  exact hAll ⟨k,hk⟩

end

end QSampVerif.HNTest.NativeMeasurement
