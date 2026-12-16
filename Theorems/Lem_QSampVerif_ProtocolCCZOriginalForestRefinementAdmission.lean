import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStrictSuccessor
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeRefinementLaw
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestLiteralFields

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (j : Roots R) (node : CCZTreeNode depth)

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Pads (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v)

/-- Every nonzero selected original clear refinement witnesses
admission of the real original raw path. This supplies the next
family used to evaluate the same accepted suffix. -/
theorem admitted_of_nonzero_refinement
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry) (raw : Path P (start+rank R j node*Rounds) Rounds)
    (prior : Transcript) (hPrior : prior.length = start+rank R j node*Rounds)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (keep : Labels → Prop) (bad : Option (Fin 14))
    (hPick : ∀ p b, (onNode R member j node L p raw).selected b ↔ keep b) :
    let cap := V.msgBound x
    let clock := start+rank R j node*Rounds
    let next := (R.rootAt j).layout.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports cap
    let F := NativePacketPathFields.adaptive P next clock Rounds raw prior
    let report := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    (∀ i : Fin (14*10), nativeUseLayerGroupWidth v i ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw i)).take cap).length) →
    36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length →
    ∀ z : OriginalCCZNodeRefinement split tracks R.π cap F report bad,
      originalCCZNodeRefinementWeight split tracks R.π cap F report q s d clear keep (bad := bad) z ≠ 0 →
    ∃ (p : Pads R member j node lam C) (s : NativeCCZKeyState v),
      let W := onNode R member j node L p raw
      W.run.stateAt split tracks start cap W.nextTranscript = some s ∧
        cczStateMembers (W.root.val*cczDistillationNodes depth) s.verifierState W.node = W.member W.root W.node := by
  intro cap clock next F report hU hS z hz
  obtain ⟨hKeep,⟨y⟩,⟨w,hw⟩,⟨bell⟩⟩ := originalCCZNodeRefinement_of_nonzero split tracks R.π cap F report q s d clear keep z hz
  let b := originalCCZNodeRefinementLabels (bad := bad) z
  exact admitted_of_clearRefinement R member j node L raw R.π F b.1 b.2 hU hS hUse hSyn hBell
    (fun p => (geometry p).perm.symm) (fun p => onNode_publicFields_eq_literal R member j node L geometry raw p prior hPrior)
    (fun p => (hPick p b).2 hKeep) y w hw bell

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
