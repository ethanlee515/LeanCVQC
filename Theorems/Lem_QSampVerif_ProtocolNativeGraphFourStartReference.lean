import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourInputWeight
import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZAmbientInput
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartDensity
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterRootReference

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript PauliBinary
open TriorthogonalCCZ FourOriginalClearFrontier
open scoped Classical Matrix Kronecker

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cols (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ
private abbrev FourRootWords (v d : ℕ) (jobs : List PreparationTreeKind) :=
  FourOriginalRosterWords d (originalRosterWidth jobs v) (Cuts jobs d)
private abbrev CCZWords (v d : ℕ) (jobs : List PreparationTreeKind) := OriginalRosterCCZRows v d jobs → Bool

private theorem tensor_mulVec_apply {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (f : A → ℂ) (g : B → ℂ) (a : A) (b : B) :
    ((M ⊗ₖ N) *ᵥ (fun z : A × B => f z.1 * g z.2)) (a,b) = (M *ᵥ f) a * (N *ᵥ g) b := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem startGraphWeight_eq_complement
    {ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (hJobs : R.jobs = Jobs lam C) (columns : Cols (V lam C) (D lam C) (Jobs lam C)) :
    R.originalCCZForestStartGraphWeight hJobs columns =
      bornWeight (fun z : CCZWords (V lam C) (D lam C) (Jobs lam C) =>
        originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())) := by
  let jobs := Jobs lam C
  let d := D lam C
  let Roots := Fin (cczRootJobIndices R.jobs).length
  let OriginalRoots := Fin (cczRootJobIndices jobs).length
  let Good := {a : PreparationRosterLeaf d jobs // jobs[a.1] = .ccz}
  let via : {a : PreparationRosterLeaf d jobs // ¬jobs[a.1] ≠ .ccz} ≃ Good :=
    Equiv.subtypeEquivProp (funext fun _ => propext not_not)
  let e := (originalCCZRosterLeafEquiv jobs d).trans via
  let j : Roots ≃ OriginalRoots := finCongr (congrArg (fun u => (cczRootJobIndices u).length) hJobs)
  let leafWeight (a : Good) := bornWeight (columns a.val.1 a.val.2)
  have hProd := e.prod_comp leafWeight
  change (∏ t : Σ _ : OriginalRoots, Fin (14^d), bornWeight
    (columns (originalCCZRosterJobIndex jobs t.1) (originalCCZRosterLeafIndex d t.1 t.2))) = _ at hProd
  rw [Fintype.prod_sigma] at hProd
  let f (k : OriginalRoots) := ∏ l : Fin (14^d), bornWeight
    (columns (originalCCZRosterJobIndex jobs k) (originalCCZRosterLeafIndex d k l))
  change (∏ k : Roots, f (j k)) = _
  exact (j.prod_comp f).trans (hProd.trans (originalRosterCCZGraphComplement_mass columns).symm)

/-- The canonical CCZ normalization removes exactly the clear
mass of the unopened original CCZ columns. -/
alias originalRosterStartGraphWeight_eq_complement := startGraphWeight_eq_complement

/-- A literal Four history coefficient and its normalized CCZ entry
consume at most the original selected clear mass. -/
theorem originalRosterGraphFour_startWeight_le
    {ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (hJobs : R.jobs = Jobs lam C) (columns : Cols (V lam C) (D lam C) (Jobs lam C))
    (η : Unit → ℂ) (weight : ℝ) :
    let v := V lam C
    let d := D lam C
    let jobs := Jobs lam C
    let width := originalRosterWidth jobs v
    let pattern (i : FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    ∀ (css : ∀ i : FourJobs jobs, AddSubgroup (Fin (width i) → ZMod 2)) (s : FourJobs jobs → ℂ)
      (F : FourOriginalRosterClear d width pattern css s 0),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    weight ≤ F.weight →
    (‖η ()‖ ^ 2 * weight) * R.originalCCZForestStartGraphWeight hJobs columns ≤
      bornWeight (fun z : (Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)) → Bool =>
        originalRosterGraphColumnVector columns η (z,())) := by
  intro v d jobs width pattern css s F hColumns hWeight
  have hComplement := startGraphWeight_eq_complement R hJobs columns
  have hGraph := originalRosterGraphFour_inputWeight css s columns F hColumns
  have hNonneg : 0 ≤ R.originalCCZForestStartGraphWeight hJobs columns := by
    rw [hComplement]
    unfold bornWeight
    positivity
  calc
    _ ≤ (‖η ()‖ ^ 2 * F.weight) * R.originalCCZForestStartGraphWeight hJobs columns :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight (sq_nonneg _)) hNonneg
    _ = _ := by
      rw [mul_assoc,hComplement,hGraph]
      unfold bornWeight
      simp only [originalRosterGraphColumnVector,mbqcOriginalTerminalLeafProduct,mul_one,norm_mul,mul_pow,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The actual post-Four forest reference carries the weight removed
from its unopened CCZ leaves by the canonical clear normalization. -/
def ProtocolNativeGraphFourStartReferenceSpec
    {ambient lam bits base sourceRounds gates reports : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^V lam C))} {tapes keys : List Str}
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (F : FourRosterReplay (V lam C) (D lam C) bits base ambient sourceRounds gates reports π (Jobs lam C) tapes keys)
    (columns : Cols (V lam C) (D lam C) (Jobs lam C))
    (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O (FourRootWords (V lam C) (D lam C) (Jobs lam C) × (CCZWords (V lam C) (D lam C) (Jobs lam C) × S)) ℂ) : Prop :=
  let v := V lam C
  let d := D lam C
  let jobs := Jobs lam C
  let width := originalRosterWidth jobs v
  let pattern (i : FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
  let Graph := OriginalRosterCCZRows v d jobs → ZMod 2 × ZMod 2
  let Roots := ∀ i : FourJobs jobs, (Fin (width i) → ZMod 2) × (Fin (width i) → ZMod 2)
  let L := F.originalRosterAfterFourCCZPlacement
  let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
  ∀ (css : ∀ i : FourJobs jobs, AddSubgroup (Fin (width i) → ZMod 2)) (s : FourJobs jobs → ℂ),
  (∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (css j) (s j))) = 1) →
  (Fintype.card Graph : ℝ)⁻¹ * (∑ c : Graph, (Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots,
    bornWeight (G *ᵥ (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η))) =
  R.originalCCZForestStartGraphWeight hJobs columns * refMass Ω (F.originalRosterAfterFourCCZOuter (aux *ᵥ η) G)

/-- The simultaneous unopened graph and retained Four root pad mean
is the exact weighted charge of the original physical CCZ input. -/
theorem protocolNativeGraphFour_startReference
    {ambient lam bits base sourceRounds gates reports : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^V lam C))} {tapes keys : List Str}
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (F : FourRosterReplay (V lam C) (D lam C) bits base ambient sourceRounds gates reports π (Jobs lam C) tapes keys)
    (columns : Cols (V lam C) (D lam C) (Jobs lam C)) (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O (FourRootWords (V lam C) (D lam C) (Jobs lam C) × (CCZWords (V lam C) (D lam C) (Jobs lam C) × S)) ℂ) :
    ProtocolNativeGraphFourStartReferenceSpec R hJobs F columns η aux G := by
  delta ProtocolNativeGraphFourStartReferenceSpec
  intro v d jobs width pattern Graph Roots L Ω css s hUnit
  let Q := FourRootWords v d jobs
  let B := CCZWords v d jobs
  let u (z : B) := originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())
  let exterior := aux *ᵥ η
  let keep (c : Graph) := mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η
  let updated (c : Graph) := (mbqcTerminalRowPad c ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (fun z : B × S => u z.1 * exterior z.2)
  have hKeep (c : Graph) : keep c = updated c := by
    have hColumns (z : B × S) : originalRosterCCZGraphComplement columns η z = u z.1 * η z.2 := by
      simp only [u,originalRosterCCZGraphComplement,mul_one]
    unfold keep updated
    rw [funext hColumns]
    funext ⟨a,b⟩
    change ((mbqcTerminalRowPad c ⊗ₖ aux) *ᵥ (fun z : B × S => u z.1 * η z.2)) (a,b) = _
    rw [tensor_mulVec_apply,tensor_mulVec_apply,Matrix.one_mulVec]
  have hRoot (c : Graph) := fourOriginalRosterIdealRoots_meanMass (d := d) width pattern css s (keep c) hUnit G
  let E := Equiv.prodAssoc Q B S
  have hReindex : refMass (liveReference Q (liveReference B (amplitudeDensity exterior))) G =
      refMass (liveReference (Q × B) (amplitudeDensity exterior)) (G.submatrix id E) := by
    have hMap := mbqcLiveReference_regroup (Equiv.refl (Q × B)) (amplitudeDensity exterior)
    let U := liveReference Q (liveReference B (amplitudeDensity exterior))
    have hTransport : refMass (U.submatrix E E) (G.submatrix id E) = refMass U G := by
      rw [refMass_reindex_columns]
      congr 1
    exact hTransport.symm.trans (congrArg (fun M => refMass M (G.submatrix id E)) hMap)
  have hCCZ := originalCCZPad_spectatorReference_average (Q := Q) u exterior G
  have hOuter := F.originalRosterAfterFourCCZOuter_refMass exterior G
  have hWeight := startGraphWeight_eq_complement R hJobs columns
  calc
    _ = (Fintype.card Graph : ℝ)⁻¹ * ∑ c : Graph, refMass (liveReference Q (amplitudeDensity (keep c))) G := by
      exact congrArg ((Fintype.card Graph : ℝ)⁻¹ * ·) (Finset.sum_congr rfl (fun c _ => hRoot c))
    _ = bornWeight u * refMass (liveReference Q (liveReference B (amplitudeDensity exterior))) G := by
      simp_rw [hKeep]
      exact hCCZ
    _ = _ := (congrArg₂ (· * ·) hWeight.symm (hReindex.trans hOuter.symm))

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
