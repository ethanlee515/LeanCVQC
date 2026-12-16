import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphActualFiber
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileRead
import Theorems.Lem_QSampVerif_ProtocolOriginalForestTargetOrderTape

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation TriorthogonalCCZ
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) :=
  (protocolPreparationJobs lam C)[j].copies (TargetOriginalTreeDepth lam C)
private abbrev Code (lam : ℕ) (C : TargetCircuit) :=
  Equiv.Perm (Fin (3*7^TargetOriginalCodeLevel lam C))
private abbrev ForestOrder (lam : ℕ) (C : TargetCircuit) := OriginalForestOrderControl lam C → Bool
private abbrev TargetOrder (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The exact source, rank, color, and remaining order coordinates
held fixed while varying the code and the two actual CCZ order words. -/
abbrev OriginalRankedGraphCodeOrderBackground (lam : ℕ) (C : TargetCircuit) :=
  (Qubits 0 × Qubits 0) × (OriginalForestTargetOrderOtherJobs lam C → Bool) ×
    ((j : Jobs lam C) → Qubits (Copies lam C j)) × ((j : Jobs lam C) → Equiv.Perm (Fin (Copies lam C j)))

/-- Release the shared original code permutation and the disjoint
Section 10 and target order coordinates in the literal rank law. -/
def originalRankedGraphCodeOrderFiber (lam : ℕ) (C : TargetCircuit) :
    OriginalRankedGraphCoins lam C ≃
      OriginalRankedGraphCodeOrderBackground lam C × Code lam C × ForestOrder lam C × TargetOrder lam C :=
  let exactFields := protocolPreparationExactCoinFields lam C
  let orders := originalForestTargetDecodedOrderFields lam C
  let perms := protocolPreparationPermutationFields lam C
  let split := exactFields.trans ((Equiv.refl _).prodCongr (orders.prodCongr (Equiv.refl _)))
  (split.prodCongr perms).trans {
    toFun := fun ⟨⟨extra,⟨forest,target,other⟩,colors⟩,code,ranks⟩ => ((extra,other,colors,ranks),code,forest,target)
    invFun := fun ⟨⟨extra,other,colors,ranks⟩,code,forest,target⟩ => (⟨extra,⟨forest,target,other⟩,colors⟩,code,ranks)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The original full exact roster mean contains a uniform code and
two independent uniform order means at each fixed background. -/
theorem originalRankedGraphCodeOrderFiber_average (lam : ℕ) (C : TargetCircuit)
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] (read : OriginalRankedGraphCoins lam C → Y) :
    let E := originalRankedGraphCodeOrderFiber lam C
    (Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ • (∑ x, read x) =
      (Fintype.card (OriginalRankedGraphCodeOrderBackground lam C) : ℂ)⁻¹ •
        ∑ b : OriginalRankedGraphCodeOrderBackground lam C, (Fintype.card (Code lam C) : ℂ)⁻¹ •
          ∑ π : Code lam C, (Fintype.card (ForestOrder lam C) : ℂ)⁻¹ •
            ∑ o : ForestOrder lam C, (Fintype.card (TargetOrder lam C) : ℂ)⁻¹ •
              ∑ t : TargetOrder lam C, read (E.symm (b,π,o,t)) := by
  intro E
  let row (b : OriginalRankedGraphCodeOrderBackground lam C) (x : Code lam C × ForestOrder lam C × TargetOrder lam C) :=
    read (E.symm (b,x))
  rw [nativeMBQCUniform_reindex_split E read row (fun _ _ => rfl)]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [nativeMBQCUniform_reindex_split (Equiv.refl _) (row b) (fun π ot => row b (π,ot)) (fun _ _ => rfl)]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun π _ => ?_
  exact nativeMBQCUniform_reindex_split (Equiv.refl _) (fun ot => row b (π,ot))
    (fun o t => row b (π,o,t)) (fun _ _ => rfl)

/-- The encoded original roster reads the three released coordinates
at the physical code, Section 10, and target addresses. -/
theorem originalRankedGraphCodeOrderFiber_encoded (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (x : OriginalRankedGraphCoins lam C) :
    let codeOrder := (originalRankedGraphCodeOrderFiber lam C x).2
    let tape := earlier ++ List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
      (protocolCoinPrecision (protocolScale lam C.encode.length)) x.1 x.2)
    let orders := protocolDistillationOrderTable lam C earlier.length tape
    protocolPrivatePermutation lam C earlier.length tape = codeOrder.1 ∧
      (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = codeOrder.2.1 a) ∧
      ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = codeOrder.2.2 (i,g) := by
  intro codeOrder tape orders
  exact ⟨protocolPreparationPermutationFields_encoded lam C earlier x.1 x.2,
    originalForestTargetDecodedOrderFields_encoded_read lam C earlier x.1 x.2⟩

/-- The pristine recorded handoff reads the same coordinates from its
literal roster tape at the original private preparation boundary. -/
theorem originalRankedGraphCodeOrderFiber_pristine (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (x : OriginalRankedGraphCoins lam C) :
    let codeOrder := (originalRankedGraphCodeOrderFiber lam C x).2
    let tape := protocolNativePristineRankedRosterTape lam C boundary x
    let orders := protocolDistillationOrderTable lam C boundary tape
    protocolPrivatePermutation lam C boundary tape = codeOrder.1 ∧
      (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = codeOrder.2.1 a) ∧
      ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = codeOrder.2.2 (i,g) := by
  simpa only [protocolNativePristineRankedRosterTape,List.length_replicate] using
    originalRankedGraphCodeOrderFiber_encoded lam C (List.replicate boundary false) x

/-- The actual original ledger reads the released Section 10 order at
each physical node, via its original target instruction index. -/
theorem originalRankedGraphCodeOrderFiber_pristineForestOrder {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (boundary : ℕ) (x : OriginalRankedGraphCoins lam C)
    (hOrders : R.orders = protocolDistillationOrderTable lam C boundary
      (protocolNativePristineRankedRosterTape lam C boundary x))
    (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode (TargetOriginalTreeDepth lam C))
    (i : Fin 14) (g : Fin 3) :
    R.originalCCZForestOrder j n i g =
      (originalRankedGraphCodeOrderFiber lam C x).2.2.1 ((targetOriginalCCZRootEquiv R hJobs).symm j,n,i,g) := by
  let e := targetOriginalCCZRootEquiv R hJobs
  obtain ⟨a,rfl⟩ := e.surjective j
  change R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt (e a)).before n) i g) false = _
  rw [hOrders,e.symm_apply_apply,originalForestCCZOrderJob_native R hJobs a n i g]
  exact (originalRankedGraphCodeOrderFiber_pristine lam C boundary x).2.1 (a,n,i,g)

end

end QSampVerif.HNTest.NativeMeasurement
