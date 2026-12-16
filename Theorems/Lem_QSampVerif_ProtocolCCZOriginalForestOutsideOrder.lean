import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureOutside
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOrderWindow

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (j : Roots R) (node : CCZTreeNode depth)
private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Pads := R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v)

/-- The current physical preparation job cannot occur among any of the
passive groups, even when the alternative member itself stays unopened. -/
theorem outside_aux_ne_current
    (i : Roots R) (n : CCZTreeNode depth)
    (hOutside : ∀ p : CCZNodeAuxPacket,
      (.inl (i,.inr (n,p)) : R.OriginalCCZForestSlot lam C) ∈ R.OriginalCCZForestOutside member j node) :
    (i,n) ≠ (j,node) := by
  intro h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  let p : CCZNodeAuxPacket := .gadget 0 0 ((false,0),0)
  exact (hOutside p).2 ⟨.inr (n,p),Or.inl ⟨p,rfl⟩,rfl⟩

/-- A different original node cannot use the current node's control
order address for any of its auxiliary preparations. -/
theorem auxOrderAddress_ne_control {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C)
    (i j : Roots S) (n m : CCZTreeNode (TargetOriginalTreeDepth lam C)) (a : CCZPreparedAuxJob)
    (hDiff : (i,n) ≠ (j,m)) (c : Fin 14) (g : Fin 3) :
    (auxJob (before := (S.rootAt i).before) (after := (S.rootAt i).after) n a).val ≠
      cczUseControlJob (firstNodeJob (S.rootAt j).before m) c g := by
  let E := targetOriginalCCZRootEquiv S hJobs
  obtain ⟨x,rfl⟩ := E.surjective i
  obtain ⟨y,rfl⟩ := E.surjective j
  let p := a.nodePacket a.first
  let q : CCZNodeAuxPacket := .gadget c g ((false,0),0)
  let A := targetOriginalInternalCCZJob S hJobs x n p
  let B := targetOriginalInternalCCZJob S hJobs y m q
  have hA : (auxJob (before := (S.rootAt (E x)).before) (after := (S.rootAt (E x)).after) n a).val = A.val := by
    change _ = (cczGlobalAuxJob (S.rootAt (E x)).before (S.rootAt (E x)).after n (cczPreparedAuxPacketEquiv p)).val
    rw [show p = a.nodePacket a.first from rfl,a.nodePacket_chart,auxJob_packet]
  have hB : cczUseControlJob (firstNodeJob (S.rootAt (E y)).before m) c g = B.val := by
    change _ = (cczGlobalAuxJob (S.rootAt (E y)).before (S.rootAt (E y)).after m (cczPreparedAuxPacketEquiv q)).val
    rw [cczGlobalAuxJob_val]
    change cczUseControlJob (firstNodeJob (S.rootAt (E y)).before m) c g =
      firstNodeJob (S.rootAt (E y)).before m + (229 + (finProdFinEquiv (c,g) : Fin 42).val)
    unfold cczUseControlJob
    omega
  intro h
  have he : A.val = B.val := hA.symm.trans (h.trans hB)
  have hRoot : x = y := targetCCZRosterInterval_unique x y _
    (targetOriginalInternalCCZJob_interval S hJobs x n p).2
    (he.symm ▸ (targetOriginalInternalCCZJob_interval S hJobs y m q).2)
  subst y
  have hNode := (cczGlobalAuxJob_same (S.rootAt (E x)).before (S.rootAt (E x)).after n m
    (cczPreparedAuxPacketEquiv p) (cczPreparedAuxPacketEquiv q) he).1
  exact hDiff (Prod.ext rfl hNode)

/-- The current order mean preserves each decoded outside auxiliary
preparation bit at its original absolute roster address. -/
theorem originalCCZForestDecodedOrderWindow_eq_outside_aux {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C)
    (k : ℕ) (hk : k < S.nodes) (p : Fin k → Fin 14 → Fin 3 → Bool)
    (o o' : Fin 14 → Fin 3 → Bool) (f : Fin (S.nodes-(k+1)) → Fin 14 → Fin 3 → Bool)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (i : Roots S) (n : CCZTreeNode (TargetOriginalTreeDepth lam C)) (a : CCZPreparedAuxJob) :
    let address := S.literalForestNodeEquiv.symm ⟨k,hk⟩
    let m := auxJob (before := (S.rootAt i).before) (after := (S.rootAt i).after) n a
    let j := Fin.cast (congrArg List.length ((S.rootAt i).jobsEq.symm.trans hJobs)) m
    let M := originalForestTargetDecodedOrderFields lam C
    let F (u : Fin 14 → Fin 3 → Bool) :=
      (S.originalCCZForestChronologicalOrders hJobs).symm ((NativeCCZRun.originalCCZForestOrderWindow hk).symm (p,u,f))
    (i,n) ≠ address → M.symm (F o,target,other) j = M.symm (F o',target,other) j := by
  intro address m j M F hOutside
  exact S.originalCCZForestDecodedOrderWindow_eq_off_current hJobs k hk p o o' f target other j
    (auxOrderAddress_ne_control S hJobs i address.1 n address.2 a hOutside)

/-- The exact decoded preparation order word obtained by replacing
the current original node's order and holding all other fields fixed. -/
def originalCCZForestDecodedOrderWord {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C)
    (k : ℕ) (hk : k < S.nodes) (p : Fin k → Fin 14 → Fin 3 → Bool)
    (o : Fin 14 → Fin 3 → Bool) (f : Fin (S.nodes-(k+1)) → Fin 14 → Fin 3 → Bool)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool) : List Bool :=
  List.ofFn ((originalForestTargetDecodedOrderFields lam C).symm
    ((S.originalCCZForestChronologicalOrders hJobs).symm ((NativeCCZRun.originalCCZForestOrderWindow hk).symm (p,o,f)),target,other))

theorem originalCCZForestDecodedOrderWord_current {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C)
    (j : Roots S) (node : CCZTreeNode (TargetOriginalTreeDepth lam C))
    (p : Fin (S.literalForestNodeEquiv (j,node)).val → Fin 14 → Fin 3 → Bool)
    (o : Fin 14 → Fin 3 → Bool)
    (f : Fin (S.nodes-((S.literalForestNodeEquiv (j,node)).val+1)) → Fin 14 → Fin 3 → Bool)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (i : Fin 14) (g : Fin 3) :
    let h := S.literalForestNodeEquiv (j,node)
    (originalCCZForestDecodedOrderWord S hJobs h.val h.isLt p o f target other).getD
      (cczUseControlJob (firstNodeJob (S.rootAt j).before node) i g) false = o i g := by
  intro h
  have he : S.literalForestNodeEquiv.symm ⟨h.val,h.isLt⟩ = (j,node) := S.literalForestNodeEquiv.symm_apply_apply _
  have ho := S.originalCCZForestDecodedOrderWindow_current hJobs h.val h.isLt p o f target other i g
  let address := S.literalForestNodeEquiv.symm ⟨h.val,h.isLt⟩
  change (originalCCZForestDecodedOrderWord S hJobs h.val h.isLt p o f target other).getD
    (cczUseControlJob (firstNodeJob (S.rootAt address.1).before address.2) i g) false = o i g at ho
  rw [show address = (j,node) from he] at ho
  exact ho

theorem originalCCZForestDecodedOrderWord_aux {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C) (j : Roots S) (node : CCZTreeNode (TargetOriginalTreeDepth lam C))
    (p : Fin (S.literalForestNodeEquiv (j,node)).val → Fin 14 → Fin 3 → Bool)
    (o o' : Fin 14 → Fin 3 → Bool)
    (f : Fin (S.nodes-((S.literalForestNodeEquiv (j,node)).val+1)) → Fin 14 → Fin 3 → Bool)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (i : Roots S) (n : CCZTreeNode (TargetOriginalTreeDepth lam C)) (a : CCZPreparedAuxJob) (hDiff : (i,n) ≠ (j,node)) :
    let h := S.literalForestNodeEquiv (j,node)
    let t := auxJob (before := (S.rootAt i).before) (after := (S.rootAt i).after) n a
    (originalCCZForestDecodedOrderWord S hJobs h.val h.isLt p o f target other).getD t.val false =
      (originalCCZForestDecodedOrderWord S hJobs h.val h.isLt p o' f target other).getD t.val false := by
  intro h t
  have he : S.literalForestNodeEquiv.symm ⟨h.val,h.isLt⟩ = (j,node) := S.literalForestNodeEquiv.symm_apply_apply _
  have ht : t.val < (protocolPreparationJobs lam C).length := t.isLt.trans_eq (congrArg List.length ((S.rootAt i).jobsEq.symm.trans hJobs))
  have hAux := originalCCZForestDecodedOrderWindow_eq_outside_aux S hJobs h.val h.isLt p o o' f target other i n a (he.symm ▸ hDiff)
  unfold originalCCZForestDecodedOrderWord
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ht),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ht),List.getElem_ofFn,List.getElem_ofFn]
  exact hAux

/-- The actual prepared auxiliary order reads its own absolute roster
bit, also at an address that was never opened by the current node. -/
theorem replayBlock_auxOrder_eq_getD
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p : Pads (C := C) (lam := lam) R member j node) (i : Roots R) (n : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
    (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs i).auxOriginalOrder gates reports
      (L.witness p).layout.keyDigits hSlots n a =
    (FourRosterReplay.secrets (L.witness p).layout.tapes).getD
      (auxJob (before := (R.rootAt i).before) (after := (R.rootAt i).after) n a).val false := by
  let B := (L.witness p).layout
  let A := R.originalCCZReplayBlock B L.originalJobs i
  let t := auxJob (before := (R.rootAt i).before) (after := (R.rootAt i).after) n a
  have hFit : t.val < (FourRosterReplay.secrets B.tapes).length := by
    rw [FourRosterReplay.secrets,List.length_map,← B.tapesLength,← L.originalJobs,(R.rootAt i).jobsEq]
    exact t.isLt
  change A.auxOriginalOrder gates reports B.keyDigits hSlots n a = (FourRosterReplay.secrets B.tapes).getD t.val false
  rw [List.getD_eq_getElem _ _ hFit]
  rfl

/-- The exact passive physical column depends only on the surviving
auxiliary preparation orders and the fixed target orders. -/
def OriginalCCZOutsideOrderSpec
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (M : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (seed : Pads (C := C) (lam := lam) R member j node)
    (clear : Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Roots R → QState ambient) (blank : QState ambient)
    (leaf : Roots R → Fin (14^depth) → Bool)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient) : Prop :=
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
  let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C (rank R j node) member)
  let ξ := R.originalCCZForestExterior all retired blank
  (∀ p i, (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs i).place = (R.rootAt i).layout.place) →
  (∀ p i, (R.originalCCZReplayBlock (M.witness p).layout M.originalJobs i).place = (R.rootAt i).layout.place) →
  R.OriginalCCZForestClearInvariant leaf (rank R j node) clear →
  (∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π) →
  (∀ p, (M.witness p).layout.perm = flatTrapPermutation R.π) →
  (∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes) →
  (∀ p, FourRosterReplay.secrets (M.witness p).layout.tapes = FourRosterReplay.secrets (M.witness seed).layout.tapes) →
  (∀ (i : Roots R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u)) →
  (∀ a u, place (.inr a,u) = fresh (a,u)) →
  (∀ z : Qubits ambient, ξ (ambientPacketBasis all z).2 = (∏ i : Roots R, retired i z) * blank z) →
  (∀ (i : Roots R) n (a : CCZPreparedAuxJob), (i,n) ≠ (j,node) →
    let t := auxJob (before := (R.rootAt i).before) (after := (R.rootAt i).after) n a
    (FourRosterReplay.secrets (L.witness seed).layout.tapes).getD t.val false =
      (FourRosterReplay.secrets (M.witness seed).layout.tapes).getD t.val false) →
  ∀ a : J → Pad (Positions v),
    pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a =
      pureNodeOutside R member j node M seed hSlots clear order fresh retired blank a

/-- Holding the surviving original order addresses fixed leaves the
actual passive column unchanged throughout the current order average. -/
theorem pureNodeOutside_eq_of_outsideOrders
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (M : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (seed : Pads (C := C) (lam := lam) R member j node)
    (clear : Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Roots R → QState ambient) (blank : QState ambient)
    (leaf : Roots R → Fin (14^depth) → Bool)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient) :
    OriginalCCZOutsideOrderSpec R member j node L M hSlots seed clear order fresh retired blank leaf place := by
  delta OriginalCCZOutsideOrderSpec
  intro J all ξ hL hM hClear hCodeL hCodeM hTapeL hTapeM hPlace hFresh hξ hAux a
  have hLeft := (pureNodeOutside_uniform_of_recorded R member j node L seed hSlots hL
    (replayBlock_recordedAux_of_jobs L hSlots) clear order fresh retired blank
    leaf hClear hCodeL hTapeL place hPlace hFresh hξ).2
  have hRight := (pureNodeOutside_uniform_of_recorded R member j node M seed hSlots hM
    (replayBlock_recordedAux_of_jobs M hSlots) clear order fresh retired blank
    leaf hClear hCodeM hTapeM place hPlace hFresh hξ).2
  let φL := R.originalCCZForestPreparedOutsideGroup (L.witness seed).layout L.originalJobs member j node gates reports hSlots clear order
  let φM := R.originalCCZForestPreparedOutsideGroup (M.witness seed).layout M.originalJobs member j node gates reports hSlots clear order
  have hGroups : φL = φM := by
    funext g
    rcases g with (⟨i,c⟩|⟨i,n,z⟩)|c
    · rfl
    · apply congrArg (fun b => originalAuxRootBareColumn v b z)
      exact (replayBlock_auxOrder_eq_getD R member j node L hSlots seed i n.1 z).trans
        ((hAux i n.1 z (outside_aux_ne_current R (C := C) (lam := lam) member j node i n.1 n.2.2)).trans
          (replayBlock_auxOrder_eq_getD R member j node M hSlots seed i n.1 z).symm)
    · rfl
  funext x
  rw [hLeft a x, hRight a x]
  change (packetBankPadMatrix R.π _ *ᵥ R.originalCCZForestOutsideClearProduct member j node φL) _ * _ =
    (packetBankPadMatrix R.π _ *ᵥ R.originalCCZForestOutsideClearProduct member j node φM) _ * _
  rw [hGroups]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
