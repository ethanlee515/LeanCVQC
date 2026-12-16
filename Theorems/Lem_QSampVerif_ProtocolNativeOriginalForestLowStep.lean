import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestAdmittedStep
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestLowReadout
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureOutside

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
variable (j : Roots R) (node : CCZTreeNode (D lam C))

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev clock := start beforeCCZ lam C + rank R j node*Rounds
private abbrev nextClock := start beforeCCZ lam C + (rank R j node+1)*Rounds
private abbrev PadTable (m : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  R.originalCCZForestSlots lam C k m → Pad (Positions (V lam C))
private abbrev Family (m : Roots R → CCZPublicMembers (D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C

variable (L : Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R member (rank R j node))
variable (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)

/-- The actual low continuation of an admitted original cell is the
weighted uniform-pad average of its next original forest read. All
alternative inactive and retired records enter the same visible
ciphertext operator used by the trace budget. -/
theorem OriginalForestPositiveNodeCell.lowStep {before after : List PreparationTreeKind}
    (a : Path P (clock (beforeCCZ := beforeCCZ) R j node) Rounds) (m : Pick)
    (cell : OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node L place orders slots a m)
    (hGeom : L.HasGeometry)
    (hData : ∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p))
    (hFixedTape : ∀ p q, secrets (L.witness p).layout.tapes = secrets (L.witness q).layout.tapes)
    (Q : CCZGlobalPreparationLayout (V lam C) (D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (common : Transcript) (hCommon : common.length = clock (beforeCCZ := beforeCCZ) R j node)
    (clear : Roots R → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (hFresh : ∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (rank R j node) i) (retired i))
    (hBlank : ∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (q : Mask (V lam C)) (s : Syn (V lam C) × Syn (V lam C)) (d : OriginalDecoderPauliTape (V lam C))
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (bad : Option (Fin 14))
    (hClean : ∀ i, bad = some i → ∀ a ≠ i, clear j (node.childSource a) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (hLow : originalCCZNodeLow (V lam C) split q s d bad)
    (aux : UseAuxiliaryPads (Pad (Positions (V lam C)))) (opened : OriginalNodeOpenedKeys (V lam C))
    (nodeOrder : Fin 14 → Fin 3 → Bool)
    (fallback : RegisterBasis (V lam C) 3 → ℂ) (hFallback : nativePlainMass fallback = 1) :
    let x := commonInput lam C
    let v := V lam C
    let cap := Vfy.msgBound x
    let k := rank R j node
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let chosen := currentMember R member j node m
    let B := selectedFamily R member j node L m
    let z : PadTable R chosen k := fun _ => ⟨0,0⟩
    let W := onNode R chosen j node B z a
    let command := Q.originalCCZSelectedNodeNext node (chosen j) split tracks (clock (beforeCCZ := beforeCCZ) R j node) g r cap
    let F := NativePacketPathFields.adaptive P command (clock (beforeCCZ := beforeCCZ) R j node) Rounds a common
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tail := originalPlacedTailReports v cap F
    let M := Q.originalCCZNodeRetainedOperator node (chosen j) split tracks cap F q s d G bad
    let K (i : Inactive v) (l : SyndromeRetiredBank v) (a : Alt v) :=
      Q.originalNodeFrontierAmbientOperator node (chosen j) split tracks records tail M i l a
    let child (w : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (w i)
    let cc (i : Fin 14) := clear j (node.childSource i)
    let weight := originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d cc W.selected (bad := bad)
    let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d cc fallback (bad := bad)
    let clear' (h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad) := Function.update clear j
      (Function.update (clear j) (.inr node) (parent h))
    let retired' (i : Inactive v) (l : SyndromeRetiredBank v) :=
      R.originalCCZForestRetiredUpdate chosen j node Q split tracks retired (records,tail,i,l)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) chosen j node
    let out := pureNodeOutside R chosen j node B z slots clear orders fresh retired blank
    let TPad := PadTable R chosen (k+1)
    letI : Fintype TPad := Fintype.ofFinite _
    let inv := (Fintype.card TPad : ℂ)⁻¹
    let remain := prior.rounds x-nextClock (beforeCCZ := beforeCCZ) R j node + (targetReadRounds lam C).length
    ∀ T : Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R chosen (k+1),
      ReplaysNode R chosen j node B T a →
      (∀ p, let A := T.witness p
        cell.read p = nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
          (nextClock (beforeCCZ := beforeCCZ) R j node) remain A.prior) →
      (∀ p : PadTable R chosen k, (onNode R chosen j node B p a).publicFields = F) ∧
      inv • (∑ p : TPad,
        Q.originalNodePauliReadout node (chosen j) split tracks R.π cap F q s d G (D p).1 child (out (D p).2)
          (cell.read p) W.selected) =
      ∑ h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad, (↑(weight h) : ℂ) • ∑ i, ∑ l, ∑ b,
        inv • ∑ p : TPad,
          let A := T.witness p
          nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
            (nextClock (beforeCCZ := beforeCCZ) R j node) remain A.prior
            (amplitudeDensity (K i l b *ᵥ R.originalCCZForestPureKet A.layout T.originalJobs (k+1) chosen
              g r slots (clear' h) (occupiedPadValue p) orders fresh (retired' i l) blank)) := by
  intro x v cap k g r chosen B z W command F raw records tail M K child cc weight parent clear' retired' D out TPad
  letI : Fintype TPad := Fintype.ofFinite _
  intro inv remain T replay hRead
  let E := selectedPadEquiv R member j node lam C m
  have hB (p : PadTable R chosen k) : B.witness p = L.witness (E.symm p) :=
    (congrArg B.witness (E.apply_symm_apply p).symm).trans (selectedFamily_witness R member j node L m (E.symm p))
  have hGeomB : B.HasGeometry := fun p => by rw [hB]; exact hGeom _
  have hCodeB (p : PadTable R chosen k) : (B.witness p).layout.perm = flatTrapPermutation R.π := by
    rw [hB]
    rw [(hData (E.symm p)).view.perm,(hGeom (E.symm p)).perm]
  have hOrderB (p q : PadTable R chosen k) : secrets (B.witness p).layout.tapes = secrets (B.witness q).layout.tapes := by
    rw [hB,hB]
    exact hFixedTape _ _
  have hRetB (i : Roots R) := R.originalCCZForestResidue_of_pastMembers k member chosen
    (currentMember_past R member j node m) i (retired i) (hRet i)
  have hOut (p : TPad) : SupportedAwayFrom (Set.range (Q.fullBankPlace node (chosen j))) (out (D p).2) :=
    pureNodeOutside_supported R chosen j node Q hChart B hGeomB z slots clear orders fresh retired blank hFresh hRetB hBlank _
  have hLowRead := originalSelectedLowCell_read_next R chosen j node Q hChart B hGeomB T a replay slots hCodeB hOrderB
    z clear orders fresh retired blank (hRetB j) F q s d G bad hClean hLow aux opened nodeOrder fallback hFallback
    W.selected cell.read hOut
  refine ⟨fun p => onNode_publicFields_eq_common R chosen j node B hGeomB Q hChart a p common hCommon,hLowRead.trans ?_⟩
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg ((↑(weight h) : ℂ) • ·)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
  apply congrArg (inv • ·)
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg (fun read => read (amplitudeDensity (K i l b *ᵥ R.originalCCZForestPureKet (T.witness p).layout
    T.originalJobs (k+1) chosen g r slots (clear' h) (occupiedPadValue p) orders fresh (retired' i l) blank))) (hRead p)

end

end QSampVerif.HNTest.NativeMeasurement
