import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRecordedFactorGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphTerminalGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalScheduledPlainInput
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCopyProduct

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

variable {P : Prover} {p q : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

theorem transport_angle_heq (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (t : ℕ) (ht : t < r.count) :
    HEq (r.angle t) ((r.transport h).angle t) := by
  have he := mbqcOriginalRosterAngles_geometry (S := S) h cap (fun i => p[i].choice.mode)
    (fun i => q[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) r.angles t ht
  exact (cast_heq _ _).symm.trans (heq_of_eq he.symm)

theorem transport_label_heq (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (t : ℕ) :
    HEq (r.label t).1 ((r.transport h).label t).1 ∧ HEq (r.label t).2 ((r.transport h).label t).2 := by
  let lp := mbqcOriginalRosterCuts_public_width p S cap (fun i => p[i].choice.mode)
    (fun k => nativePacketProverStep P (start+k)) t
  let lq := mbqcOriginalRosterCuts_public_width q S cap (fun i => q[i].choice.mode)
    (fun k => nativePacketProverStep P (start+k)) t
  let width := congrFun (mbqcOriginalRosterGraphWidth_geometry h) t
  constructor
  · change HEq (cast (congrArg NativeMeasuredWord lp.symm) (r.pauli t).1)
      (cast (congrArg NativeMeasuredWord lq.symm) (cast (congrArg NativeMeasuredWord width) (r.pauli t).1))
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  · change HEq (cast (congrArg NativeMeasuredWord lp.symm) (r.pauli t).2)
      (cast (congrArg NativeMeasuredWord lq.symm) (cast (congrArg NativeMeasuredWord width) (r.pauli t).2))
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)

/-- On a real copy, installing the same transported charge gives the
same original clear input, independently of other copies' instructions. -/
theorem originalGraphRealCopyInput_geometry
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (hp : p[i].shape.trapColor = none) (hq : q[mbqcOriginalRosterGeometryCopies h i].shape.trapColor = none) :
    let E := mbqcOriginalRosterGeometryVertex h 0 i
    mbqcOriginalGraphModeInput p i =
      mbqcOriginalGraphModeInput q (mbqcOriginalRosterGeometryCopies h i) ∘ Equiv.arrowCongr E (Equiv.refl Bool) := by
  intro E
  funext x
  rw [mbqcOriginalGraphModeInput_real p i hp]
  change _ = mbqcOriginalGraphModeInput q (mbqcOriginalRosterGeometryCopies h i) (x ∘ E.symm)
  rw [mbqcOriginalGraphModeInput_real q _ hq]
  exact (E.symm.prod_comp (fun j => equatorialState 0 (x j))).symm

/-- The terminal clear factor on an unrestricted decoded word. The
literal graph and paired-clear tests are applied outside this column. -/
def uncheckedTerminalCopy (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (count : ℕ) (hc : count = r.count)
    (i : Fin p.length) (hi : 0 < p[i].shape.columns) (frame : ℕ → Bool)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (d : MBQCOriginalDecodedWords r.width 0 count) :
    (Fin p[i].shape.rows → Bool) → ℂ :=
  let hc' : count = mbqcPlanEdgeRounds p := hc
  let j (t : ℕ) (_ : 0 ≤ t) (ht : t < 0+count) :=
    mbqcOriginalEdgeCopy p (hc' ▸ (Nat.zero_add count ▸ ht))
  let hOwner (t : ℕ) (ht : 0 ≤ t) (ht' : t < 0+count) :=
    ⟨j t ht ht',mbqcOriginalGraphRecordOwner_of_lt p (hc' ▸ (Nat.zero_add count ▸ ht'))⟩
  let initial : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,u.charge i⟩
  let next := mbqcOriginalRecordedFactorAdvance p cap (fun k => p[k].choice.mode)
    (fun t => nativePacketProverStep P (start+t)) r.raw r.angle r.label frame
  let record := mbqcOriginalAddressedRecords (mbqcOriginalGraphRecordOwner p) r.width 0 count hOwner d
  let state := mbqcOriginalAddressedRecordRun (mbqcOriginalGraphRecordOwner p) r.width next i 0 count (record i) initial
  mbqcOriginalRosterTerminalCopyFactor p (by simpa only [physicalReadPathEnd_eq_add,Nat.zero_add,hc] using r.last_ge)
    i hi state

/-- At an admitted strict graph reply, the local recorded factor is
the unchecked factor on that same literal decoded word. -/
theorem copyFactor_on_strictChoice (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (cols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (i : Fin p.length)
    (frame : ℕ → Bool) (u : MBQCOriginalRosterCoherentSide P.n p S 0)
    (dec : NativeFramedOutcomes r.width r.accepts 0 r.count) (x : Fin p[i].shape.rows → Bool) :
    let d := (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count dec).val
    r.copyFactor cols frame u i (r.decodedCopies dec i,x) =
      r.uncheckedTerminalCopy r.count rfl i (cols i) frame u d x := by
  intro d
  let strict := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count dec
  let owner := mbqcOriginalGraphRecordOwner p
  let hOwner (t : ℕ) (_ : 0 ≤ t) (ht : t < 0+r.count) : ∃ i, owner t = some i :=
    let hClock : t < r.count := Nat.zero_add r.count ▸ ht
    ⟨mbqcOriginalEdgeCopy p hClock,mbqcOriginalGraphRecordOwner_of_lt p hClock⟩
  have hPass : mbqcOriginalAddressedRecordPass owner r.width r.accepts i 0 r.count (r.splitRecord d i) :=
    (mbqcOriginalAddressedRecords_pass owner r.width r.accepts 0 r.count hOwner d).mpr strict.property i
  change (if decide (mbqcOriginalAddressedRecordPass owner r.width r.accepts i 0 r.count (r.splitRecord d i))
    then r.uncheckedTerminalCopy r.count rfl i (cols i) frame u d x else 0) = _
  exact if_pos (decide_eq_true hPass)

/-- A selected real copy has the same unchecked clear column under
changes to other original preparation jobs, with its own plan and
original source charge held fixed. -/
theorem uncheckedTerminalCopy_transport (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (hpCol : 0 < p[i].shape.columns) (hqCol : 0 < q[mbqcOriginalRosterGeometryCopies h i].shape.columns)
    (hPlan : p[i] = q[mbqcOriginalRosterGeometryCopies h i])
    (hReal : p[i].shape.trapColor = none)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (v : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hCharge : mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge)
    (frame : ℕ → Bool) (d : MBQCOriginalDecodedWords r.width 0 r.count) :
    let j := mbqcOriginalRosterGeometryCopies h i
    let t := r.transport h
    let step k := nativePacketProverStep P (start+k)
    let hWidth := mbqcOriginalRosterCuts_widthGeometry (S := S) h cap
      (fun k => p[k].choice.mode) (fun k => q[k].choice.mode) step
    let hCount : r.count = t.count := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
    let d' := d.transport (fun k => cast (congrArg NativeMeasuredWord (hWidth k))) 0 r.count
    let row := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    r.uncheckedTerminalCopy r.count rfl i hpCol frame u d =
      t.uncheckedTerminalCopy r.count hCount j hqCol frame v d' ∘ Equiv.arrowCongr row (Equiv.refl Bool) := by
  intro j t step hWidth hCount d' row
  have hLocal : p[i].choice.mode = q[j].choice.mode := congrArg (fun p : MBQCCopyPlan => p.choice.mode) hPlan
  have hReal' : q[j].shape.trapColor = none :=
    (congrArg (fun p : MBQCCopyPlan => p.shape.trapColor) hPlan).symm.trans hReal
  let U : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,u.charge i⟩
  let W : MBQCOriginalCopyFactor q 0 j := ⟨mbqcOriginalGraphModeInput q j,v.charge j⟩
  have hSource : U.charge = W.charge ∘ mbqcOriginalRosterGeometryVertex h 0 i := by
    have hu := mbqcOriginalRosterGeometryCharacters_apply h 0 u.charge i
    rw [hCharge] at hu
    funext x
    let E := mbqcOriginalRosterGeometryVertex h 0 i
    exact (congrArg (u.charge i) (E.symm_apply_apply x)).symm.trans (congrFun hu (E x)).symm
  have hInitial := (mbqcOriginalRosterGeometryFactor_eq h 0 i U W).mpr
    ⟨originalGraphRealCopyInput_geometry h i hReal hReal',hSource⟩
  exact mbqcOriginalRosterRecordedTerminalUnchecked_geometry h rfl hCount cap
    (fun k => p[k].choice.mode) (fun k => q[k].choice.mode) step r.raw i hLocal hpCol hqCol frame
    r.angle t.angle r.label t.label d
    (fun k hk => ⟨r.transport_angle_heq h k hk,r.transport_label_heq h k⟩) U W hInitial

end

end QSampVerif.MBQCOriginalRankedGraphRecord
