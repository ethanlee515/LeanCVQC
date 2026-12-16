import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestClearInvariant
import Theorems.Lem_QSampVerif_CCZNativeOriginalCleanClassification
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeTransitionData

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

private abbrev ForestRoot := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear := R.ForestRoot → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Leaf := R.ForestRoot → Fin (14^depth) → Bool

/-- The clean or arbitrary decoder route is fixed by the public graph
fault support. It is independent of the code and strict clear outcomes. -/
noncomputable def originalCCZNodeBadIndex (leaf : R.Leaf) (j : R.ForestRoot) (node : CCZTreeNode depth) : Option (Fin 14) :=
  if originalCCZPropagatedFault (leaf j) node = false then some (originalCCZDistinguishedChild (leaf j) node) else none

/-- At the actual node cut the chosen one-bad branch has the original
ideal clear input at every nondistinguished child. -/
theorem originalCCZNodeBadIndex_other (leaf : R.Leaf) (clear : R.Clear) (j : R.ForestRoot) (node : CCZTreeNode depth)
    (h : R.OriginalCCZForestClearInvariant leaf (R.literalForestNodeEquiv (j,node)).val clear)
    (i : Fin 14) (hi : R.originalCCZNodeBadIndex leaf j node = some i) (a : Fin 14) (ha : a ≠ i) :
    clear j (node.childSource a) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) := by
  have hClean : originalCCZPropagatedFault (leaf j) node = false := by
    by_contra hn
    rw [originalCCZNodeBadIndex,if_neg hn] at hi
    cases hi
  have hBad : originalCCZDistinguishedChild (leaf j) node = i := Option.some.inj (by
    simpa only [originalCCZNodeBadIndex,if_pos hClean] using hi)
  exact (R.originalCCZForestClearInvariant_child leaf clear j node h a).2
    (originalCCZDistinguishedChild_good (leaf j) node hClean a (hBad.symm ▸ ha))

/-- The original strict low refinement gives the next actual normalized
clear forest, with every clean parent restored to ideal magic. -/
theorem originalCCZNodeRefinement_invariant {n : ℕ} (leaf : R.Leaf) (clear : R.Clear)
    (j : R.ForestRoot) (node : CCZTreeNode depth)
    (h : R.OriginalCCZForestClearInvariant leaf (R.literalForestNodeEquiv (j,node)).val clear)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (cap : ℕ) (F : NativePacketPathFields n)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let bad := R.originalCCZNodeBadIndex leaf j node
    let parent := originalCCZNodeRefinementParent split tr R.π cap F raw q s d
      (fun i => clear j (node.childSource i)) fallback (bad := bad)
    ∀ h' : OriginalCCZNodeRefinement split tr R.π cap F raw bad,
      R.OriginalCCZForestClearInvariant leaf ((R.literalForestNodeEquiv (j,node)).val+1)
        (Function.update clear j (Function.update (clear j) (.inr node) (parent h'))) := by
  intro raw bad parent z
  have hMass := originalCCZNodeRefinementParent_mass split tr R.π cap F raw q s d
    (fun i => clear j (node.childSource i)) fallback hFallback bad z
  apply R.originalCCZForestClearInvariant_next leaf clear j node (parent z) hMass _ h
  intro hz
  have hBad : bad = some (originalCCZDistinguishedChild (leaf j) node) := if_pos hz
  have hIdeal (b : Option (Fin 14)) (hb : b = some (originalCCZDistinguishedChild (leaf j) node))
      (a : OriginalCCZNodeRefinement split tr R.π cap F raw b) :
      originalCCZNodeRefinementParent split tr R.π cap F raw q s d
        (fun i => clear j (node.childSource i)) fallback a =
        authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) := by
    subst b
    rfl
  exact hIdeal bad hBad z

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
