import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeTransitionCharge
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSurvivingPads
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestExterior

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 12500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
variable (member : Roots R → CCZPublicMembers depth) (j : Roots R) (node : CCZTreeNode depth)

/-- The uniform frontier reference used by the original forest
accounts for the entire coherent exterior and all retired records. -/
def originalCCZForestReference {roles : ℕ} (all : Placed v roles ambient)
    (retired : Roots R → QState ambient) (blank : QState ambient) : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  (liveReference (RegisterBasis v roles) (amplitudeDensity (R.originalCCZForestExterior all retired blank))).submatrix
    (ambientPacketBasis all) (ambientPacketBasis all)

/-- The exact original low operators, paired with their physical next
retired records, have the same total charge as the common literal
Pauli cell. -/
theorem originalCCZForestLowCharge_eq {before after : List PreparationTreeKind} {n roles outside later : ℕ}
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (all : Placed v roles ambient) (outsideWires : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (Q.fullBankPlace node (member j))) (Set.range outsideWires))
    (hAll : Set.range all = Set.range (Q.fullBankPlace node (member j)) ∪ Set.range outsideWires)
    (hNext : Set.range advance = Set.range (Q.originalNodeDecoderActivePlace node (member j)) ∪ Set.range outsideWires)
    (hRetired : ∀ z ∈ node.retiredNodePackets (member j), ∀ u, Q.place (z,u) ∉ Set.range advance)
    (retired : Roots R → QState ambient) (blank : QState ambient)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (bad : Option (Fin 14)) :
    let ξ := R.originalCCZForestExterior all retired blank
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm
      (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i)
    let tail := originalPlacedTailReports v cap F
    let M := Q.originalCCZNodeRetainedOperator node (member j) split tr cap F q s d G bad
    let ρ (i : Inactive v) (l : SyndromeRetiredBank v) :=
      R.originalCCZForestReference advance (R.originalCCZForestRetiredUpdate member j node Q split tr retired (records,tail,i,l)) blank
    let K (i : Inactive v) (l : SyndromeRetiredBank v) (a : Alt v) :=
      Q.originalNodeFrontierAmbientOperator node (member j) split tr records tail M i l a
    (∀ x : Qubits ambient, ξ (ambientPacketBasis all x).2 = (∏ i : Roots R, retired i x) * blank x) →
    (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : Alt v, refMass (ρ i l) (K i l a)) =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        Q.originalNodeLiteralPlacedCharge node (member j) split tr cap F q s d all advance ξ G i l := by
  intro ξ records tail M ρ K hξ
  let E := Q.originalNodeRetiredParentPlacement node (member j) split tr
  let outside (i : Inactive v) (l : SyndromeRetiredBank v) :=
    Q.originalCCZPlacedNextOutsideColumn node (member j) split tr all advance (records,tail,i,l) ξ
  have hOutside (i : Inactive v) (l : SyndromeRetiredBank v) :
      R.originalCCZForestExterior advance
        (R.originalCCZForestRetiredUpdate member j node Q split tr retired (records,tail,i,l)) blank = outside i l := by
    funext a
    let x := (ambientPacketBasis advance).symm (0,a)
    let retired' := R.originalCCZForestRetiredUpdate member j node Q split tr retired (records,tail,i,l)
    change (∏ i, retired' i x) * blank x =
      if (E x).2 = (records,tail,i,l) then ξ (ambientPacketBasis all x).2 else 0
    rw [hξ x,Fintype.prod_eq_mul_prod_compl j,Fintype.prod_eq_mul_prod_compl j]
    have hOther : (∏ i ∈ ({j}ᶜ : Finset (Roots R)), retired' i x) = ∏ i ∈ ({j}ᶜ : Finset (Roots R)), retired i x := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k ≠ j := by simpa using hk
      simp only [retired',originalCCZForestRetiredUpdate,Function.update_of_ne hk']
    rw [hOther]
    simp only [retired',originalCCZForestRetiredUpdate,Function.update_self]
    by_cases hr : (Q.originalNodeRetiredParentPlacement node (member j) split tr x).2 = (records,tail,i,l)
    · simp only [E,hr,if_true]
    · simp only [E,hr,if_false,zero_mul]
  have hRef (i : Inactive v) (l : SyndromeRetiredBank v) :
      ρ i l = (liveReference (RegisterBasis v later) (amplitudeDensity (outside i l))).submatrix
        (ambientPacketBasis advance) (ambientPacketBasis advance) := by
    unfold ρ originalCCZForestReference
    rw [hOutside i l]
  refine Eq.trans ?_ (Q.originalNodeRetainedOperators_charge node (member j) split tr cap F q s d all outsideWires advance
    hApart hAll hNext hRetired ξ G bad)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun Ω => refMass Ω (K i l a)) (hRef i l)

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
