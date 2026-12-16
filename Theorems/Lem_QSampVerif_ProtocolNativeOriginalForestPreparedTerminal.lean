import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestVisibleTarget
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestFamilyGeometry
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureTransport
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRecordedPad

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

/-- Reindexing a physical pad family by the common public run leaves
its actual verifier witnesses and pad assignments unchanged. -/
def rebase
    {v d ambient lam past start gates reports : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R T : NativeCCZRun v d ambient) (hJobs : R.jobs = T.jobs)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers d)
    (L : OriginalCCZPhysicalBoundaryFamily T (member ∘ (R.originalCCZRootIndexEquiv T hJobs).symm) past
      V x start gates reports split tracks lam C) :
    OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C := by
  let e := R.originalCCZRootIndexEquiv T hJobs
  let E := R.originalCCZForestOccupiedTransport (lam := lam) (C := C) T hJobs past member
  refine ⟨hJobs.trans L.originalJobs,fun p => L.witness (p ∘ E.symm),fun p => L.fresh (p ∘ E.symm),?_,?_⟩
  · intro p j n hj
    let W := L.witness (p ∘ E.symm)
    have hRank := R.literalForestNodeEquiv_of_jobs T hJobs j n
    have hSelected := L.selected (p ∘ E.symm) (e j) n (hRank.symm ▸ hj)
    have hRoot : R.originalCCZRootIndexEquiv W.run ((hJobs.trans L.originalJobs).trans W.jobs.symm) j =
        T.originalCCZRootIndexEquiv W.run (L.originalJobs.trans W.jobs.symm) (e j) := Fin.ext rfl
    change W.member (R.originalCCZRootIndexEquiv W.run ((hJobs.trans L.originalJobs).trans W.jobs.symm) j) n = member j n
    rw [hRoot]
    exact hSelected.trans (congrArg (fun y => member y n) (e.symm_apply_apply j))
  · intro p a
    let W := L.witness (p ∘ E.symm)
    let b := E a
    have hPad := L.pad (p ∘ E.symm) b
    let hR := (hJobs.trans L.originalJobs).trans W.jobs.symm
    let hT := L.originalJobs.trans W.jobs.symm
    have hSlot : R.originalCCZForestSlotTransport W.run hR a.val = T.originalCCZForestSlotTransport W.run hT b.val := by
      change R.originalCCZForestSlotTransport W.run hR a.val =
        T.originalCCZForestSlotTransport W.run hT (R.originalCCZForestSlotTransport T hJobs a.val)
      rcases a.val with ⟨j,s⟩|z
      · apply congrArg Sum.inl
        exact Prod.ext (Fin.ext rfl) rfl
      · rfl
    change W.physicalPad (L.fresh (p ∘ E.symm)) (R.originalCCZForestSlotTransport W.run hR a.val) = p a
    rw [hSlot]
    exact hPad.trans (congrArg p (E.symm_apply_apply a))

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → Fin (14^d) → Bool
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient

/-- The shared terminal target chart identifies both the unopened
fresh wires and the support of the carried blank exterior. -/
theorem protocolNativeOriginalForest_preparedTerminalGeometry
    {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {lam : ℕ} {C : TargetCircuit} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (member : Roots R → CCZPublicMembers (D lam C)) (hDepth : 0 < D lam C)
    (L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy (commonInput lam C) (beforeCCZ.rounds (commonInput lam C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C)
    (p : R.originalCCZForestSlots lam C R.nodes member → Pad (Positions (V lam C)))
    (chart : TargetSelectedPhysicalInput (V lam C) lam C (Pprep lam C).n)
    (fresh : Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n) :
    let W := L.witness p
    let T := W.run
    let geom := T.targetOriginalCCZForestPlace W.layout W.jobs W.roster hDepth W.seed
    let live := T.originalCCZForestPlaceOn geom (T.originalCCZForestSlots lam C T.nodes W.member)
    W.layout.selectedPhysicalInput T W.jobs hDepth W.seed = chart →
    (∀ a, fresh a = chart.originalFreshWire a) → SupportedAwayFrom chart.initialWires blank →
    fresh = targetOriginalFreshPacketPlacement W.layout T W.jobs W.roster hDepth W.seed ∧
      SupportedAwayFrom (Set.range live) blank := by
  intro W T geom live hChart hFresh hBlank
  have hLast : R.nodes = T.nodes := congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes (D lam C))
    (L.originalJobs.trans W.jobs.symm)
  have hMember (j : Roots T) : W.member j (cczTreeRoot hDepth) =
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) W.seed.verifierState (cczTreeRoot hDepth) := by
    have h : (T.literalForestNodeEquiv (j,cczTreeRoot hDepth)).val < R.nodes :=
      (T.literalForestNodeEquiv (j,cczTreeRoot hDepth)).isLt.trans_le hLast.ge
    exact (W.frontier.usedMembers j (cczTreeRoot hDepth) h).symm
  have hRange := T.targetOriginalCCZForestTerminal_range W.layout W.jobs W.roster hDepth W.seed W.member hMember
  change Set.range live = (W.layout.selectedPhysicalInput T W.jobs hDepth W.seed).initialWires at hRange
  have hLive := hRange.trans (congrArg TargetSelectedPhysicalInput.initialWires hChart)
  refine ⟨Function.Embedding.ext fun a => ?_,hLive.symm ▸ hBlank⟩
  exact (hFresh a).trans (congrArg (fun input => input.originalFreshWire a) hChart.symm)

private theorem pureKet_agrees_on_livePads
    {v d ambient lam k gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v d ambient) (B : TargetAcceptedLayout v d ambient lam C) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (member : Roots R → CCZPublicMembers d)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Clear R) (p q : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (retired : Roots R → QState ambient) (blank : QState ambient)
    (hPad : ∀ a ∈ R.originalCCZForestSlots lam C k member, p a = q a) :
    R.originalCCZForestPureKet B hJobs k member gates reports slots clear p order fresh retired blank =
      R.originalCCZForestPureKet B hJobs k member gates reports slots clear q order fresh retired blank := by
  have hFresh : R.originalCCZForestFreshKet order fresh p = R.originalCCZForestFreshKet order fresh q := by
    funext x
    unfold NativeCCZRun.originalCCZForestFreshKet
    refine Finset.prod_congr rfl fun a _ => ?_
    have h := funext (fun r => hPad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)) trivial)
    rw [h]
  funext x
  unfold NativeCCZRun.originalCCZForestPureKet
  rw [hFresh]
  apply congrArg (· * _)
  refine Finset.prod_congr rfl fun j _ => ?_
  apply congrArg (· * retired j x)
  unfold NativeCCZRun.originalCCZForestTreeKet originalArbitraryFrontier
  apply congrArg (· * _)
  refine Finset.prod_congr rfl fun a ha => ?_
  unfold originalArbitrarySourceColumn NativeCCZRun.originalCCZForestPaddedColumns
  have h := funext fun r : Fin 3 => hPad (.inl (j,a.packet (member j) r)) (Or.inl ⟨a,ha,r,rfl⟩)
  rw [h]

/-- A genuine terminal pad witness uses the clear and retired columns
of its visible row, indexed by the same original root ordinals. -/
def ProtocolNativeOriginalForestPreparedTerminalSpec
    {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {lam : ℕ} {C : TargetCircuit} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (P : Prover) (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (state : R.OriginalCCZForestVisibleState P) (blank : QState (Pprep lam C).n)
    (fault : Leaf R) (clear : Clear R) (hDepth : 0 < D lam C)
    (slots : Slots lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh lam C (Pprep lam C).n)
    (L : OriginalCCZPhysicalBoundaryFamily R state.member R.nodes Vfy (commonInput lam C) (beforeCCZ.rounds (commonInput lam C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C)
    (p : R.originalCCZForestSlots lam C R.nodes state.member → Pad (Positions (V lam C))) : Prop :=
  let W := L.witness p
  let T := W.run
  let e := R.originalCCZRootIndexEquiv T (L.originalJobs.trans W.jobs.symm)
  let geom := T.targetOriginalCCZForestPlace W.layout W.jobs W.roster hDepth W.seed
  let final := T.originalCCZForestPlaceOn geom (T.originalCCZForestSlots lam C T.nodes W.member)
  (∀ j, (Finset.univ.filter (fun l => fault j l = true)).card < 2^D lam C) →
  R.OriginalCCZForestClearInvariant fault R.nodes clear →
  (∀ j, (R.rootAt j).layout.TreeResidueSupported (state.member j) (R.originalCCZTreePrefix R.nodes j) (state.retired j)) →
  SupportedAwayFrom (Set.range final) blank →
  W.layout.originalTargetCCZOrder = order →
  fresh = targetOriginalFreshPacketPlacement W.layout T W.jobs W.roster hDepth W.seed →
  ∃ F : OriginalForestCleanPreparedState W hDepth,
    F.fault = fault ∘ e.symm ∧ F.clear = clear ∘ e.symm ∧
    F.retired = state.retired ∘ e.symm ∧ F.blank = blank ∧
    F.exterior = (fun x => (∏ j, state.retired j x) * blank x) ∧
    R.originalCCZForestPureKet W.layout L.originalJobs R.nodes state.member
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear (occupiedPadValue p)
      order fresh state.retired blank = F.ket slots (L.fresh p)

/-- The genuine terminal verifier copy has the same normalized clear
frontier and exterior as its visible original forest trajectory. -/
theorem protocolNativeOriginalForest_preparedTerminal
    {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {lam : ℕ} {C : TargetCircuit} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (P : Prover) (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (state : R.OriginalCCZForestVisibleState P) (blank : QState (Pprep lam C).n)
    (fault : Leaf R) (clear : Clear R) (hDepth : 0 < D lam C)
    (slots : Slots lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh lam C (Pprep lam C).n)
    (L : OriginalCCZPhysicalBoundaryFamily R state.member R.nodes Vfy (commonInput lam C) (beforeCCZ.rounds (commonInput lam C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C)
    (p : R.originalCCZForestSlots lam C R.nodes state.member → Pad (Positions (V lam C))) (hGeometry : L.HasGeometry) :
    ProtocolNativeOriginalForestPreparedTerminalSpec P R state blank fault clear hDepth slots order fresh L p := by
  delta ProtocolNativeOriginalForestPreparedTerminalSpec
  intro W T e geom final hLow hClear hRetired hBlank hOrder hFresh
  let faultW := fault ∘ e.symm
  let clearW := clear ∘ e.symm
  let retiredW := state.retired ∘ e.symm
  have hMember (j : Roots T) : W.member j = state.member (e.symm j) := by
    funext n
    have h := L.selected p (e.symm j) n (R.literalForestNodeEquiv (e.symm j,n)).isLt
    change W.member (e (e.symm j)) n = _ at h
    rw [e.apply_symm_apply] at h
    exact h
  have hClearW : T.OriginalCCZForestClearInvariant faultW T.nodes clearW := by
    intro j a h
    rw [T.originalCCZTreePrefix_complete] at h
    have hSource : a ∈ cczLiveSources (R.originalCCZTreePrefix R.nodes (e.symm j)) := by
      rwa [R.originalCCZTreePrefix_complete]
    exact hClear (e.symm j) a hSource
  have hRetiredW (j : Roots T) :
      (T.originalCCZReplayBlock W.layout W.jobs j).TreeResidueSupported (W.member j)
        (T.originalCCZTreePrefix T.nodes j) (retiredW j) := by
    have hSamePlace := (hGeometry p).place (e.symm j).val (e.symm j).isLt (e (e.symm j)).isLt
    change (R.rootAt (e.symm j)).layout.place = (T.rootAt (e (e.symm j))).layout.place at hSamePlace
    rw [e.apply_symm_apply] at hSamePlace
    have hBlock := (T.originalCCZReplayBlock W.layout W.jobs j).place_eq_of_roster (T.rootAt j).layout
      ((W.layout.originalCCZBlock_roster (W.jobs.symm.trans (T.rootAt j).jobsEq)).trans
        (W.roster.trans (T.rootAt j).rosterEq.symm))
    have hPlace := hBlock.trans hSamePlace.symm
    have h := hRetired (e.symm j)
    unfold TreeResidueSupported RetiredAgree at h ⊢
    rw [hPlace,hMember,T.originalCCZTreePrefix_complete]
    rw [R.originalCCZTreePrefix_complete] at h
    exact h
  let F : OriginalForestCleanPreparedState W hDepth :=
    ⟨faultW,clearW,fun j => hLow (e.symm j),hClearW,retiredW,blank,hRetiredW,hBlank⟩
  refine ⟨F,rfl,rfl,rfl,rfl,?_,?_⟩
  · funext x
    exact congrArg (· * blank x) (e.symm.prod_comp (fun j => state.retired j x))
  · let padSlot := R.originalCCZForestSlotTransport (lam := lam) (C := C) T (L.originalJobs.trans W.jobs.symm)
    let padW := occupiedPadValue p ∘ padSlot.symm
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    have hLast : R.nodes = T.nodes := congrArg
      (fun jobs => (cczRootJobIndices jobs).length * cczDistillationNodes (D lam C)) (hGeometry p).jobs
    have hMembers : state.member ∘ e.symm = W.member := funext fun j => (hMember j).symm
    have hValues (a : T.OriginalCCZForestSlot lam C) (ha : a ∈ T.originalCCZForestSlots lam C T.nodes W.member) :
        padW a = W.physicalPad (L.fresh p) a := by
      let b := padSlot.symm a
      have hMapped : padSlot b ∈ T.originalCCZForestSlots lam C R.nodes (state.member ∘ e.symm) := by
        rw [hLast,hMembers,padSlot.apply_symm_apply]
        exact ha
      have hb := (R.originalCCZForestSlotTransport_mem T (L.originalJobs.trans W.jobs.symm) R.nodes state.member b).mp hMapped
      let t : R.originalCCZForestSlots lam C R.nodes state.member := ⟨b,hb⟩
      have h := L.pad p t
      change W.physicalPad (L.fresh p) (padSlot b) = p t at h
      rw [padSlot.apply_symm_apply] at h
      exact (occupiedPadValue_at p t).trans h.symm
    have hTransport := R.originalCCZForestPureKet_transport T W.layout L.originalJobs W.jobs (hGeometry p)
      state.member g r slots clear (occupiedPadValue p) order fresh state.retired blank
    let applyKet (args : ℕ × (Roots T → CCZPublicMembers (D lam C)) × (TargetCCZIndex lam C → Fin 3 → Bool) × Fresh lam C (Pprep lam C).n) :=
      T.originalCCZForestPureKet W.layout W.jobs args.1 args.2.1 g r slots clearW padW args.2.2.1 args.2.2.2 retiredW blank
    have hArguments : (R.nodes,state.member ∘ e.symm,order,fresh) =
        (T.nodes,W.member,W.layout.originalTargetCCZOrder,
          targetOriginalFreshPacketPlacement W.layout T W.jobs W.roster hDepth W.seed) :=
      Prod.ext hLast (Prod.ext hMembers (Prod.ext hOrder.symm hFresh))
    have hArgs := congrArg applyKet hArguments
    have hPadAgree := pureKet_agrees_on_livePads T W.layout W.jobs W.member slots clearW padW (W.physicalPad (L.fresh p))
      W.layout.originalTargetCCZOrder (targetOriginalFreshPacketPlacement W.layout T W.jobs W.roster hDepth W.seed)
      retiredW blank hValues
    have hAligned : T.originalCCZForestPureKet W.layout W.jobs R.nodes (state.member ∘ e.symm)
        g r slots clearW padW order fresh retiredW blank = F.ket slots (L.fresh p) := hArgs.trans hPadAgree
    exact hTransport.trans hAligned

end

end QSampVerif.HNTest.NativeMeasurement
