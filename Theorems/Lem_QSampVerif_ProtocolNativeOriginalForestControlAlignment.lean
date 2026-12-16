import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadFoldLow
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOrderWindow

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation HonestSourceEval
open TriorthogonalCCZ NativeCCZRun CCZGlobalPreparationLayout CCZInjection
open scoped Classical

noncomputable section

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Order := Fin 14 → Fin 3 → Bool

/-- The actual order word decoded by the native fold instantiates the
uniform chronological order coordinate at every literal forest node. -/
theorem originalForestPrivateOrder_reassembled {lam : ℕ} {C : TargetCircuit}
    {Pprep : ℕ → TargetCircuit → Prover}
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (hLength : (protocolPreparationJobs lam C).length = R.roster.length) (π : Equiv.Perm (Positions (V lam C)))
    (control : Fin R.nodes → Order) (target : TargetCCZIndex lam C × Fin 3 → Bool)
    (other : OriginalForestTargetOrderOtherJobs lam C → Bool) (k : Fin R.nodes) :
    let table := (originalForestTargetDecodedOrderFields lam C).symm
      ((R.originalCCZForestChronologicalOrders hJobs).symm control,target,other)
    let word := List.ofFn table
    have hw : word.length = R.roster.length := (List.length_ofFn).trans hLength
    let T := R.withSecrets π word hw
    originalForestPrivateOrder (R := T) k.val = control k := by
  intro table word hw T
  let E := originalCCZForestOrderWindow k.isLt
  let decoded := E control
  have hCurrent (i : Fin 14) (g : Fin 3) := originalCCZForestDecodedOrderWindow_current R hJobs k.val k.isLt
    decoded.1 decoded.2.1 decoded.2.2 target other i g
  have hTape : E.symm (decoded.1,decoded.2.1,decoded.2.2) = control := E.symm_apply_apply control
  have hAt : decoded.2.1 = control k := originalCCZForestOrderWindow_current k.isLt control
  let address := R.literalForestNodeEquiv.symm k
  have hk : (T.literalForestNodeEquiv (address.1,address.2)).val = k.val :=
    congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply k)
  refine (congrArg (originalForestPrivateOrder (R := T)) hk.symm).trans
    ((originalForestPrivateOrder_at (R := T) address.1 address.2).trans ?_)
  funext i g
  have h := hCurrent i g
  dsimp only at h
  let lookup (a : Fin R.nodes → Order) := (List.ofFn ((originalForestTargetDecodedOrderFields lam C).symm
      ((R.originalCCZForestChronologicalOrders hJobs).symm a,target,other))).getD
      (cczUseControlJob (firstNodeJob (R.rootAt (R.literalForestNodeEquiv.symm k).1).before (R.literalForestNodeEquiv.symm k).2) i g)
      false
  change lookup (E.symm (decoded.1,decoded.2.1,decoded.2.2)) = decoded.2.1 i g at h
  change lookup control = control k i g
  exact (congrArg lookup hTape).symm.trans (h.trans (congrArg (fun o : Order => o i g) hAt))

end

end QSampVerif.HNTest.NativeMeasurement
