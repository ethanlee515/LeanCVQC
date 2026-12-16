import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalCoins
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOrderWindow

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 13100
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation TrapCode TriorthogonalCCZ
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Code (lam : ℕ) (C : TargetCircuit) := Equiv.Perm (Positions (V lam C))
private abbrev Target (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Pick := Fin 14 → Fin 3 → Bool

/-- The genuine native secret table on a pristine ranked tape is the
reassembled order word of the background, chronological forest, and target. -/
theorem originalRankedGraphForest_orderTable {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (boundary : ℕ) (x : OriginalRankedGraphCoins lam C) :
    let fields := originalRankedGraphPhysicalCodeOrderFiber lam C x
    let code := fields.2
    let chronological := (R.originalCCZForestChronologicalOrders hJobs) code.2.1
    protocolDistillationOrderTable lam C boundary (protocolNativePristineRankedRosterTape lam C boundary x) =
      List.ofFn ((originalForestTargetDecodedOrderFields lam C).symm
        ((R.originalCCZForestChronologicalOrders hJobs).symm chronological,code.2.2,fields.1.2.1)) := by
  intro fields code chronological
  let slots := protocolPreparationCoinSlots lam C
  let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
  let word := encodePreparationCoins slots bits x.1 x.2
  let pre := List.replicate boundary false
  let tape := protocolNativePristineRankedRosterTape lam C boundary x
  let orders := protocolDistillationOrderTable lam C boundary tape
  let exactOrder := (protocolPreparationExactCoinFields lam C x.1).2.1
  let E := originalForestTargetDecodedOrderFields lam C
  have hAt (j : Fin (Jobs lam C).length) : orders.getD j.val false = exactOrder j := by
    have he := protocolPreparationExactCoinFields_order lam C pre word j
    rw [show decodePreparationCoins slots bits word = (x.1,x.2) from decodePreparationCoins_encode _ _ _ _] at he
    simpa only [pre,orders,tape,exactOrder,word,protocolNativePristineRankedRosterTape,List.length_replicate] using he
  have hLength : orders.length = (Jobs lam C).length := by
    simp only [orders,protocolDistillationOrderTable,List.length_map,protocolPreparationRunTapes_length]
  have hTable : orders = List.ofFn exactOrder := by
    apply List.ext_getElem (hLength.trans List.length_ofFn.symm)
    intro i hi hi'
    let j : Fin (Jobs lam C).length := ⟨i,hLength ▸ hi⟩
    have hj := hAt j
    rw [List.getD_eq_getElem _ _ hi] at hj
    simpa only [List.getElem_ofFn] using hj
  have hFields : E exactOrder = (code.2.1,code.2.2,fields.1.2.1) := rfl
  have hPacked : exactOrder = E.symm (code.2.1,code.2.2,fields.1.2.1) := by
    rw [← hFields,E.symm_apply_apply]
  change orders = _
  rw [hTable,hPacked]
  simp only [chronological,Equiv.symm_apply_apply,E]

/-- Reindex the exact uniform private graph fiber in the order used by the
physical forest and target means. -/
def originalRankedGraphForestMeanEquiv {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C) :
    OriginalRankedGraphPhysicalHidden lam C ≃ Target lam C × Code lam C × (Fin R.nodes → Pick) where
  toFun x := (x.2.2,x.1,R.originalCCZForestChronologicalOrders hJobs x.2.1)
  invFun x := (x.2.1,(R.originalCCZForestChronologicalOrders hJobs).symm x.2.2,x.1)
  left_inv x := by
    rcases x with ⟨c,a,s⟩
    exact congrArg (fun u => (c,u,s)) ((R.originalCCZForestChronologicalOrders hJobs).symm_apply_apply a)
  right_inv x := by
    rcases x with ⟨s,c,a⟩
    exact congrArg (fun u => (s,c,u)) ((R.originalCCZForestChronologicalOrders hJobs).apply_symm_apply a)

theorem originalRankedGraphForestMean {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (read : OriginalRankedGraphPhysicalHidden lam C → M) :
    let E := originalRankedGraphForestMeanEquiv R hJobs
    (Fintype.card (OriginalRankedGraphPhysicalHidden lam C) : ℂ)⁻¹ • ∑ x, read x =
      (Fintype.card (Target lam C) : ℂ)⁻¹ • ∑ s : Target lam C,
        (Fintype.card (Code lam C) : ℂ)⁻¹ • ∑ π : Code lam C,
          (Fintype.card (Fin R.nodes → Pick) : ℂ)⁻¹ • ∑ a : Fin R.nodes → Pick, read (E.symm (s,π,a)) := by
  intro E
  rw [nativeMBQCUniform_reindex_split E read (fun s ca => read (E.symm (s,ca))) (fun _ _ => rfl)]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun s _ => ?_
  exact nativeMBQCUniform_reindex_split (Equiv.refl _) (fun ca => read (E.symm (s,ca)))
    (fun π a => read (E.symm (s,π,a))) (fun _ _ => rfl)

end

end QSampVerif.HNTest.NativeMeasurement
