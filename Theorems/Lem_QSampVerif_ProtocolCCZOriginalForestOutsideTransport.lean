import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideOrder

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam past : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {R : NativeCCZRun v depth ambient} {member : Roots R → CCZPublicMembers depth}

/-- Change the reference private order used to index a physical family.
The occupied slots and its genuine witnesses come from the common ledger. -/
def reorder (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)
    (orders : List Bool) (hLength : orders.length = R.roster.length) :
    OriginalCCZPhysicalBoundaryFamily (R.withSecrets R.π orders hLength) member past V x start gates reports split tracks lam C :=
  ⟨L.originalJobs,L.witness,L.fresh,L.selected,L.pad⟩

theorem reorder_witness (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)
    (orders : List Bool) (hLength : orders.length = R.roster.length)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) :
    (L.reorder orders hLength).witness p = L.witness p := rfl

/-- The actual outside ket on the same physical ledger reads its own
prepared records after the reference order table changes. -/
theorem pureNodeOutside_reorder (j : Roots R) (node : CCZTreeNode depth)
    (L : OriginalCCZPhysicalBoundaryFamily R member (R.literalForestNodeEquiv (j,node)).val
      V x start gates reports split tracks lam C)
    (orders : List Bool) (hLength : orders.length = R.roster.length)
    (seed : R.originalCCZForestSlots lam C (R.literalForestNodeEquiv (j,node)).val member → Pad (Positions v))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Roots R → QState ambient) (blank : QState ambient)
    (a : R.OriginalCCZForestOutside (lam := lam) (C := C) member j node → Pad (Positions v)) :
    pureNodeOutside (R.withSecrets R.π orders hLength) member j node (L.reorder orders hLength)
      seed hSlots clear order fresh retired blank a =
    pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a := rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
