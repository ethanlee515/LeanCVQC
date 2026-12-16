import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderFiber
import Theorems.Lem_QSampVerif_ProtocolFourActualCallbacks

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation TrapCode TriorthogonalCCZ
open scoped Classical

noncomputable section

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C

/-- The released code coordinate is the original physical trap-code
permutation used by the native CCZ and target readers. -/
abbrev OriginalRankedGraphPhysicalHidden (lam : ℕ) (C : TargetCircuit) :=
  Equiv.Perm (Positions (V lam C)) × (OriginalForestOrderControl lam C → Bool) × ((TargetCCZIndex lam C × Fin 3) → Bool)

/-- The full preparation lattice can be averaged on the original
physical code together with the two independent order words. -/
def originalRankedGraphPhysicalCodeOrderFiber (lam : ℕ) (C : TargetCircuit) :
    OriginalRankedGraphCoins lam C ≃ OriginalRankedGraphCodeOrderBackground lam C × OriginalRankedGraphPhysicalHidden lam C :=
  let e : Positions (V lam C) ≃ Fin (3*7^V lam C) := finProdFinEquiv
  (originalRankedGraphCodeOrderFiber lam C).trans ((Equiv.refl _).prodCongr (e.symm.permCongr.prodCongr (Equiv.refl _)))

/-- The physical code, Section 10 control, and target control are the
coordinates read at the actual original private tape addresses. -/
theorem originalRankedGraphPhysicalCodeOrderFiber_pristine (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (x : OriginalRankedGraphCoins lam C) :
    let hidden := (originalRankedGraphPhysicalCodeOrderFiber lam C x).2
    let tape := protocolNativePristineRankedRosterTape lam C boundary x
    let orders := protocolDistillationOrderTable lam C boundary tape
    protocolPrivatePermutation lam C boundary tape = flatTrapPermutation hidden.1 ∧
      (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = hidden.2.1 a) ∧
      ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = hidden.2.2 (i,g) := by
  intro hidden tape orders
  have h := originalRankedGraphCodeOrderFiber_pristine lam C boundary x
  have hChart : hidden.1 = PreparationTreeKind.reportPerm (V lam C) (originalRankedGraphCodeOrderFiber lam C x).2.1 := rfl
  refine ⟨h.1.trans ?_,h.2⟩
  rw [hChart,flatTrapPermutation_reportPerm]

end

end QSampVerif.HNTest.NativeMeasurement
