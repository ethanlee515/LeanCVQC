import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRecordedFactorGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphTerminalGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalScheduledPlainInput
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCopyProduct
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedPositiveBound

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

theorem uncheckedTerminalCopy_countCast (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (count : ℕ) (hc : count = r.count) (i : Fin p.length) (hi : 0 < p[i].shape.columns)
    (frame : ℕ → Bool) (u : MBQCOriginalRosterCoherentSide P.n p S 0)
    (d : MBQCOriginalDecodedWords r.width 0 count) :
    r.uncheckedTerminalCopy count hc i hi frame u d = r.uncheckedTerminalCopy r.count rfl i hi frame u
      (cast (congrArg (MBQCOriginalDecodedWords r.width 0) hc) d) := by
  subst count
  rfl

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

/-- On an admitted graph reply, a polarized terminal entry uses the
two unchecked copy columns and the original phase at its master index. -/
theorem polarizedCopy_on_strictChoice {J : Type*} [DecidableEq J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (cols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (l b : ℕ → Bool) (u v : MBQCOriginalRosterCoherentSide P.n p S 0)
    (support : Finset J) (phase : support → Fin 4)
    (dec : NativeFramedOutcomes r.width r.accepts 0 r.count) (i : J) (x : Fin p[copies i].shape.rows → Bool) :
    let d := (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count dec).val
    let left := r.uncheckedTerminalCopy r.count rfl (copies i) (cols (copies i)) l u d x
    let right := r.uncheckedTerminalCopy r.count rfl (copies i) (cols (copies i)) b v d x
    (copywisePolarizedVector support (fun j => r.copyVector cols l u (copies j))
      (fun j => r.copyVector cols b v (copies j)) phase i).ofLp (r.decodedCopies dec (copies i),x) =
      if h : i ∈ support then (2⁻¹ : ℂ) * (left + zPhase (phase ⟨i,h⟩) * right) else left := by
  intro d left right
  by_cases h : i ∈ support
  · simp only [copywisePolarizedVector,dif_pos h,WithLp.ofLp_smul,WithLp.ofLp_add,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,copyVector,
      r.copyFactor_on_strictChoice cols (copies i) l u dec x,
      r.copyFactor_on_strictChoice cols (copies i) b v dec x,left,right,d]
  · simp only [copywisePolarizedVector,dif_neg h,copyVector,WithLp.ofLp_toLp,left,
      r.copyFactor_on_strictChoice cols (copies i) l u dec x,d]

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

/-- Use the common unrestricted decoded-word equivalence to transport
the unchecked copy column directly between two original rosters. -/
theorem uncheckedTerminalCopy_transport_cast (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (hpCol : 0 < p[i].shape.columns) (hqCol : 0 < q[mbqcOriginalRosterGeometryCopies h i].shape.columns)
    (hPlan : p[i] = q[mbqcOriginalRosterGeometryCopies h i]) (hReal : p[i].shape.trapColor = none)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (v : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hCharge : mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge)
    (frame : ℕ → Bool) (d : MBQCOriginalDecodedWords r.width 0 r.count) :
    let j := mbqcOriginalRosterGeometryCopies h i
    let t := r.transport h
    let d' := cast (r.decodedWords_geometry h) d
    let row := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    r.uncheckedTerminalCopy r.count rfl i hpCol frame u d =
      t.uncheckedTerminalCopy t.count rfl j hqCol frame v d' ∘ Equiv.arrowCongr row (Equiv.refl Bool) := by
  intro j t d' row
  let ht : r.count = t.count := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  let hw := mbqcOriginalRosterCuts_widthGeometry (S := S) h cap
    (fun k => p[k].choice.mode) (fun k => q[k].choice.mode) (fun n => nativePacketProverStep P (start+n))
  let word := d.transport (fun k => cast (congrArg NativeMeasuredWord (hw k))) 0 r.count
  have hFamily : (fun k => NativeMeasuredWord (r.width k)) = (fun k => NativeMeasuredWord (t.width k)) :=
    funext fun k => congrArg NativeMeasuredWord (hw k)
  have hWord : word = cast (congrArg (fun A => MBQCOriginalCopyChoices A 0 r.count) hFamily) d :=
    MBQCOriginalCopyChoices.transport_eq_cast hFamily 0 r.count d
  have hCast : cast (congrArg (MBQCOriginalDecodedWords t.width 0) ht) word = d' := by
    rw [hWord,cast_cast]
  refine (r.uncheckedTerminalCopy_transport h i hpCol hqCol hPlan hReal u v hCharge frame d).trans ?_
  exact congrArg (fun f => f ∘ Equiv.arrowCongr row (Equiv.refl Bool))
    ((t.uncheckedTerminalCopy_countCast r.count ht j hqCol frame v word).trans
      (congrArg (t.uncheckedTerminalCopy t.count rfl j hqCol frame v) hCast))

/-- An admitted polarized real copy keeps its clear entries along
the same local source and decoded-word coordinates. -/
theorem polarizedCopy_transport {J : Type*} [DecidableEq J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (copies : J ≃ Fin p.length)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (i : J) (hPlan : p[copies i] = q[mbqcOriginalRosterGeometryCopies h (copies i)])
    (hReal : p[copies i].shape.trapColor = none)
    (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
    (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hl : mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge)
    (hr : mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge)
    (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) :
    let t := r.transport h
    let copies' := copies.trans (mbqcOriginalRosterGeometryCopies h)
    let row := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h (copies i)))
    ∀ (d' : NativeFramedOutcomes t.width t.accepts 0 t.count),
    (mbqcOriginalStrictRecordEquiv t.width t.accepts 0 t.count d').val =
      cast (r.decodedWords_geometry h) (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d).val →
    ∀ x : Fin p[copies i].shape.rows → Bool,
    (copywisePolarizedVector support (fun j => r.copyVector cp l left (copies j))
      (fun j => r.copyVector cp b right (copies j)) phase i).ofLp (r.decodedCopies d (copies i),x) =
    (copywisePolarizedVector support (fun j => t.copyVector cq l left' (copies' j))
      (fun j => t.copyVector cq b right' (copies' j)) phase i).ofLp
      (t.decodedCopies d' (copies' i),x ∘ row.symm) := by
  intro t copies' row d' hWord x
  have hL := congrFun (r.uncheckedTerminalCopy_transport_cast h (copies i) (cp (copies i)) (cq (copies' i))
    hPlan hReal left left' hl l (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d).val) x
  have hR := congrFun (r.uncheckedTerminalCopy_transport_cast h (copies i) (cp (copies i)) (cq (copies' i))
    hPlan hReal right right' hr b (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d).val) x
  rw [r.polarizedCopy_on_strictChoice copies cp l b left right support phase d i x,
    t.polarizedCopy_on_strictChoice copies' cq l b left' right' support phase d' i (x ∘ row.symm)]
  dsimp only at hL hR ⊢
  rw [hWord]
  by_cases hi : i ∈ support
  · simp only [dif_pos hi]
    exact congrArg₂ (fun a c => (2⁻¹ : ℂ) * (a + zPhase (phase ⟨i,hi⟩) * c)) hL hR
  · simp only [dif_neg hi]
    exact hL

/-- The local polarized product factors indexed in their physical
rosters agree on the selected real copy. -/
theorem polarizedPhysicalCopy_transport {J : Type*} [DecidableEq J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (copies : J ≃ Fin p.length)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (i : Fin p.length) (hPlan : p[i] = q[mbqcOriginalRosterGeometryCopies h i]) (hReal : p[i].shape.trapColor = none)
    (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
    (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hl : mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge)
    (hr : mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge)
    (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) :
    let t := r.transport h
    let copies' := copies.trans (mbqcOriginalRosterGeometryCopies h)
    let j := mbqcOriginalRosterGeometryCopies h i
    let row := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    ∀ (d' : NativeFramedOutcomes t.width t.accepts 0 t.count),
    (mbqcOriginalStrictRecordEquiv t.width t.accepts 0 t.count d').val =
      cast (r.decodedWords_geometry h) (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d).val →
    let a := copywisePolarizedVector support (fun k => r.copyVector cp l left (copies k))
      (fun k => r.copyVector cp b right (copies k)) phase
    let a' := copywisePolarizedVector support (fun k => t.copyVector cq l left' (copies' k))
      (fun k => t.copyVector cq b right' (copies' k)) phase
    let A := copies.piCongr (Z := fun m => EuclideanSpace ℂ (r.RecordedCopyBasis m)) (fun m => Equiv.refl _) a
    let B := copies'.piCongr (Z := fun m => EuclideanSpace ℂ (t.RecordedCopyBasis m)) (fun m => Equiv.refl _) a'
    ∀ x : Fin p[i].shape.rows → Bool, (A i).ofLp (r.decodedCopies d i,x) =
      (B j).ofLp (t.decodedCopies d' j,x ∘ row.symm) := by
  obtain ⟨k,rfl⟩ := copies.surjective i
  intro t copies' j row d' hWord a a' A B x
  have hA : A (copies k) = a k := copies.piCongr_apply_apply
    (W := fun m => EuclideanSpace ℂ (r.RecordedCopyBasis (copies m)))
    (Z := fun m => EuclideanSpace ℂ (r.RecordedCopyBasis m)) (fun m => Equiv.refl _) a k
  have hB : B (copies' k) = a' k := copies'.piCongr_apply_apply
    (W := fun m => EuclideanSpace ℂ (t.RecordedCopyBasis (copies' m)))
    (Z := fun m => EuclideanSpace ℂ (t.RecordedCopyBasis m)) (fun m => Equiv.refl _) a' k
  change (A (copies k)).ofLp (r.decodedCopies d (copies k),x) =
    (B (copies' k)).ofLp (t.decodedCopies d' (copies' k),x ∘ row.symm)
  rw [hA,hB]
  exact r.polarizedCopy_transport h copies cp cq k hPlan hReal left right left' right' hl hr l b support phase d d' hWord x

end

end QSampVerif.MBQCOriginalRankedGraphRecord
