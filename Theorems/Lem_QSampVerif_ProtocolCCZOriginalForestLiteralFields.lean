import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestFamilyGeometry
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestNodeSlices

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (j : Roots R) (node : CCZTreeNode depth)

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val

private theorem adaptive_congr_clock {P : Prover} {i j : ℕ} (h : i = j) {u : Transcript}
    (send : ℕ → Transcript → Str) {a : Path P i Rounds} {b : Path P j Rounds} (hRaw : HEq a b) :
    NativePacketPathFields.adaptive P (send i) i Rounds a u =
      NativePacketPathFields.adaptive P (send j) j Rounds b u := by
  subst j
  rw [eq_of_heq hRaw]

/-- The selected original packet fields come from the literal command
sequence on the shared placement. Only the length of the incoming
public prefix enters these fields. -/
theorem onNode_publicFields_eq_common {before after : List PreparationTreeKind}
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry)
    (Q : CCZGlobalPreparationLayout v depth ambient before after) (hChart : Q.place = (R.rootAt j).layout.place)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (p : R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v))
    (prior : Transcript) (hPrior : prior.length = start+rank R j node*Rounds) :
    let clock := start+rank R j node*Rounds
    let next := Q.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports (V.msgBound x)
    (onNode R member j node L p raw).publicFields =
      NativePacketPathFields.adaptive P next clock Rounds raw prior := by
  intro clock next
  let A := L.witness p
  let w := onNode R member j node L p raw
  let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
  have hr : (A.run.literalForestNodeEquiv (e j,node)).val = rank R j node :=
    R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) j node
  have hw : w.clock = clock := congrArg (fun k => start+k*Rounds) hr
  have hRaw : HEq w.raw raw :=
    eqRec_heq (φ := fun k => Path P (start+k*Rounds) Rounds) hr.symm raw
  have hRoot : w.nativeLayout.place = (A.run.rootAt (e j)).layout.place :=
    w.nativeLayout.place_eq_of_roster (A.run.rootAt (e j)).layout
      ((A.layout.originalCCZBlock_roster (A.jobs.symm.trans (A.run.rootAt (e j)).jobsEq)).trans
        (A.roster.trans (A.run.rootAt (e j)).rosterEq.symm))
  have hPlace : w.nativeLayout.place = Q.place :=
    hRoot.trans (((geometry p).place j.val j.isLt (e j).isLt).symm.trans hChart.symm)
  have hMember : w.member w.root = member j := witnessMember_root R member j node L p
  let command (i : ℕ) := Q.originalCCZSelectedNodeNext node (member j) split tracks i gates reports (V.msgBound x)
  have hF := w.nativeLayout.originalCCZSelectedNodeFields_eq_of_place Q hPlace
    node (member j) split tracks w.clock gates reports (V.msgBound x) P w.raw w.prior prior
    (w.length.trans (hw.trans hPrior.symm))
  change w.publicFields = NativePacketPathFields.adaptive P (command clock) clock Rounds raw prior
  unfold OriginalCCZNodeRealization.publicFields
  have hZero (F : NativePacketPathFields P.n) : originalNodeFieldSuffix F 0 = F := by
    let read (f : ℕ → ℕ) : NativePacketPathFields P.n :=
      ⟨fun i => F.step (f i), fun i => F.msg (f i), fun i => F.raw (f i)⟩
    change read (fun i => 0+i) = read id
    exact congrArg read (funext Nat.zero_add)
  rw [hZero,hMember]
  exact hF.trans (adaptive_congr_clock hw command hRaw)

theorem onNode_publicFields_eq_literal
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (p : R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v))
    (prior : Transcript) (hPrior : prior.length = start+rank R j node*Rounds) :
    let clock := start+rank R j node*Rounds
    let next := (R.rootAt j).layout.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports (V.msgBound x)
    (onNode R member j node L p raw).publicFields =
      NativePacketPathFields.adaptive P next clock Rounds raw prior :=
  onNode_publicFields_eq_common R member j node L geometry (R.rootAt j).layout rfl raw p prior hPrior

/-- The disclosed member guard compares the strict decoded use labels
with the actual current order bits at the common original address. -/
theorem onNode_selected_eq_common
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (p : R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v))
    (hOrders : (L.witness p).run.orders = R.orders)
    (b : (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)) :
    (onNode R member j node L p raw).selected b ↔
      ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2)
        (fun g => R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false) := by
  let A := L.witness p
  let w := onNode R member j node L p raw
  let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
  have he : e j = (geometry p).otherRoot j := Fin.ext rfl
  have hLen : (A.run.rootAt (e j)).before.length = (R.rootAt j).before.length := by
    rw [he]
    exact ((geometry p).otherRoot_beforeLength j).symm
  have hJob : firstNodeJob (A.run.rootAt (e j)).before node = firstNodeJob (R.rootAt j).before node := by
    unfold firstNodeJob
    rw [hLen]
  have ho (i : Fin 14) : w.order i =
      (fun g => R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false) := by
    funext g
    change A.run.orders.getD (cczUseControlJob (firstNodeJob (A.run.rootAt (e j)).before node) i g) false = _
    rw [hOrders,hJob]
  have hm : w.member w.root = member j := witnessMember_root R member j node L p
  change w.selected b ↔ _
  unfold OriginalCCZNodeRealization.selected
  rw [hm]
  change (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (w.order i)) ↔ _
  simp only [ho]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
