import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeTransitionData

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 11700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

attribute [local irreducible] originalNodeOutsideBellSlice originalNodeOutsideParentRow
  originalNodeCompressedCiphertextOperator originalNodeEncoderOuter originalNodeArbitraryLocalParent

/-- Both original low arms have the same visible ciphertext layout and
admit a normalized parent beneath each nonnegative strict coefficient. -/
theorem originalNodeOutsideLowRows_eq {n : ℕ}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (clear : Fin 14 → RegisterBasis v 3 → ℂ)
    (bad : Option (Fin 14)) (hClean : ∀ i, bad = some i → ∀ j ≠ i,
      clear j = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (live : RegisterKeys v 3) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (hLow : originalCCZNodeLow v split q s d bad)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out)
    (keep : Labels → Prop) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let BF := originalNodeFieldSuffix F 143
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let M := P.originalCCZNodeRetainedOperator node member split tr cap F q s d G bad
    let Q := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (P.originalNodeEncoderOuter node member split tr F G)
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear i (a i)
    let parent := originalCCZNodeRefinementParent split tr π cap F raw q s d clear fallback (bad := bad)
    (∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
        P.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
          decoded d records (originalPlacedTailReports v cap F) Q live ψ out else 0) =
      ∑ h : OriginalCCZNodeRefinement split tr π cap F raw bad,
        (↑(originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep h) : ℂ) •
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, P.originalNodeOutsideParentRow node member split tr records
          (originalPlacedTailReports v cap F) M i l (originalPaddedChildColumn π live (parent h)) out := by
  intro raw BF records M Q ψ parent
  rcases bad with i|i
  · let slice (w : Syn v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
      ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
        P.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
          decoded d records (originalPlacedTailReports v cap F) Q live ψ out else 0
    calc
      _ = ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, slice w b y := by
        change (∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b, ∑ y, slice w b y) = _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
      _ = _ := by
        have he := P.originalNodeOutsideArbitraryCells_eq node member split tr π cap F q s d clear live G fallback hFallback out keep
        dsimp only at he
        dsimp only [slice,BF,raw,Q,ψ,records,M,originalCCZNodeRetainedOperator,parent]
        rw [he]
        apply Finset.sum_congr rfl
        intro h _
        apply congrArg ((_ : ℂ) • ·)
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro r _
        exact congrArg (fun c => P.originalNodeOutsideParentRow node member split tr records
          (originalPlacedTailReports v cap F) Q a r c out) (originalPaddedChildColumn_mulVec π live (parent h))
  · have hLow' : firstOneBadHighRead v split i (nativeUseLayerTapeTable v q)
        ((nativeOriginalSyndromeMaskEquiv v).symm s) (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none :=
      hLow
    have he := P.originalNodeOutsideCleanCells_eq node member split tr π cap F i q s d aux clear
      (hClean i rfl) live G hLow' opened order out hOut keep
    dsimp only at he
    refine he.trans (Finset.sum_congr rfl fun h _ => ?_)
    apply congrArg ((_ : ℂ) • ·)
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
    exact congrArg (fun c => P.originalNodeOutsideParentRow node member split tr records
      (originalPlacedTailReports v cap F) M a r c out)
      (funext (originalPaddedChildColumn_magic π live)).symm

end CCZGlobalPreparationLayout
end QSampVerif.TriorthogonalCCZ
