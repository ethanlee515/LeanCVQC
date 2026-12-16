import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeTransitionData
import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralCharge
import Theorems.Lem_QSampVerif_CCZNativeOriginalCleanPlacedReference

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 13500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

attribute [local irreducible] originalNodeCompressedCiphertextOperator originalNodeEncoderOuter
  originalNodePlacedFrontierBellCharge

/-- The normalized ciphertext charge for every retained pure successor
is the same literal raw and Pauli charge used to bound a stopped node.
The one-bad reconstruction has exactly the same summed charge. -/
theorem originalNodeRetainedOperators_charge {n roles outside later : ℕ}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (all : Placed v roles ambient) (outsideWires : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range outsideWires))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range outsideWires)
    (hNext : Set.range advance = Set.range (P.originalNodeDecoderActivePlace node member) ∪ Set.range outsideWires)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range advance)
    (ξ : AmbientPacketReference all → ℂ) (G : Matrix (Qubits n) (Qubits ambient) ℂ) (bad : Option (Fin 14)) :
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm
      (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i)
    let tail := originalPlacedTailReports v cap F
    let Q := P.originalCCZNodeRetainedOperator node member split tr cap F q s d G bad
    let ξ' (i : Inactive v) (l : SyndromeRetiredBank v) :=
      P.originalCCZPlacedNextOutsideColumn node member split tr all advance (records,tail,i,l) ξ
    let Ω i l := (liveReference (RegisterBasis v later) (amplitudeDensity (ξ' i l))).submatrix
      (ambientPacketBasis advance) (ambientPacketBasis advance)
    (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : Alt v,
      refMass (Ω i l) (P.originalNodeFrontierAmbientOperator node member split tr records tail Q i l a)) =
    ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
      P.originalNodeLiteralPlacedCharge node member split tr cap F q s d all advance ξ G i l := by
  intro records tail Q ξ' Ω
  calc
    _ = ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        P.originalNodePlacedFrontierBellCharge node member split tr all advance ξ records tail Q i l :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
        (P.originalNodePlacedFrontierBellCharge_eq_refMass node member split tr records tail Q i l all advance ξ).symm
    _ = _ := by
      let B := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
        (P.originalNodeEncoderOuter node member split tr F G)
      unfold originalNodeLiteralPlacedCharge
      cases bad with
      | none =>
        dsimp only [Q,originalCCZNodeRetainedOperator]
      | some bad =>
        let C (i : ℕ) := NativeUseLayerRegister v split tr i (P.OriginalNodeLoadedReference node member)
        let UF := originalNodeFieldSuffix F 1
        let R := UF.readPath (fun i => nativeCCZOriginalLayerSelector v cap i) (fun _ => ∅)
        let used := R.fixedDirectPauliOperator (C := C) (nativeUseLayerPrepareAt (Ref := P.OriginalNodeLoadedReference node member) v split tr)
          0 (14*10) q (P.originalNodeEncoderOuter node member split tr F G)
        have hB : B * ((1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
            ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ P.originalNodeDecoderFixedUseRecord node member split tr records)) = B := by
          unfold B originalNodeCompressedCiphertextOperator originalNodeCiphertextTail
          exact P.originalNodeCiphertextTail_fixedUseRecord node member split tr records used (Equiv.refl _) cap F
            (fun _ => (false,false)) s d
        have h := P.originalNodePlacedFrontierBellCharge_reconstructed node member split tr all outsideWires advance
          hApart hAll hNext hRetired ξ records tail bad ((nativeOriginalSyndromeMaskEquiv v).symm s) B hB
        dsimp only [Q,originalCCZNodeRetainedOperator]
        exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
