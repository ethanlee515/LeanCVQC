import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedLocality

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

variable {P : Prover} {p q : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

private theorem realCopyAccept_of_mode (rows cols k : ℕ) (angle : ℕ → ℕ → ZMod 8) :
    mbqcOriginalCopyAccept rows cols (fun r c => .real (angle r c)) k = Finset.univ := by
  unfold mbqcOriginalCopyAccept
  split <;> simp only [nativeMBQCOriginalHorizontalPass,Finset.filter_true]

private theorem realCopyAccept (plan : MBQCCopyPlan) (h : plan.shape.trapColor = none) (k : ℕ) :
    mbqcOriginalCopyAccept plan.shape.rows plan.shape.columns plan.choice.mode k = Finset.univ := by
  unfold MBQCCopyPlan.choice
  rw [h]
  exact realCopyAccept_of_mode _ _ _ _

private theorem realWordPass {r : MBQCOriginalRankedGraphRecord P p S cap start}
    (i : Fin p.length) (hReal : p[i].shape.trapColor = none) (k : ℕ)
    (d : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p) r.width k i) :
    mbqcOriginalAddressedWordPass (mbqcOriginalGraphRecordOwner p) r.width r.accepts k i d := by
  unfold mbqcOriginalAddressedWordPass
  by_cases hOwn : mbqcOriginalGraphRecordOwner p k = some i
  · rw [dif_pos hOwn]
    have hk : k < mbqcPlanEdgeRounds p := by
      by_contra! hn
      rw [mbqcOriginalGraphRecordOwner,dif_neg (Nat.not_lt.mpr hn)] at hOwn
      simp only [reduceCtorEq] at hOwn
    have hi : mbqcOriginalEdgeCopy p hk = i := Option.some.inj
      ((mbqcOriginalGraphRecordOwner_of_lt p hk).symm.trans hOwn)
    have hAccept : r.accepts k = Finset.univ := by
      let mode (i : Fin p.length) := p[i].choice.mode
      let step (k : ℕ) := nativePacketProverStep P (start+k)
      have forCut (C : MBQCOriginalRosterCut p S k (step k))
          (hC : C = mbqcOriginalRosterCutAt p S hk cap mode (step k)) : C.accept = Finset.univ := by
        subst C
        exact realCopyAccept _ (hi.symm ▸ hReal) _
      exact forCut _ (mbqcOriginalRosterCuts_eq_cutAt (S := S) p hk cap mode step)
    rw [hAccept]
    exact Finset.mem_univ _
  · exact dif_neg hOwn ▸ trivial

private theorem realRecordPass (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (i : Fin p.length) (hReal : p[i].shape.trapColor = none) (k n : ℕ)
    (d : MBQCOriginalCopyChoices
      (fun j => MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p) r.width j i) k n) :
    mbqcOriginalAddressedRecordPass (mbqcOriginalGraphRecordOwner p) r.width r.accepts i k n d := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    obtain ⟨w,d⟩ := d
    exact ⟨realWordPass i hReal k w,ih (k+1) d⟩

/-- A real graph copy contributes its local factor on the whole
unrestricted graph alphabet, including replies failing another copy's check. -/
theorem copyFactor_onRealWord (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (cols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (i : Fin p.length)
    (hReal : p[i].shape.trapColor = none) (frame : ℕ → Bool)
    (side : MBQCOriginalRosterCoherentSide P.n p S 0)
    (d : MBQCOriginalDecodedWords r.width 0 r.count) (x : Fin p[i].shape.rows → Bool) :
    r.copyFactor cols frame side i (r.splitRecord d i,x) =
      r.uncheckedTerminalCopy r.count rfl i (cols i) frame side d x := by
  let pass := mbqcOriginalAddressedRecordPass (mbqcOriginalGraphRecordOwner p) r.width r.accepts i 0 r.count (r.splitRecord d i)
  change (if decide pass then r.uncheckedTerminalCopy r.count rfl i (cols i) frame side d x else 0) = _
  rw [if_pos (decide_eq_true (realRecordPass r i hReal 0 r.count (r.splitRecord d i)))]

/-- The unrestricted real factor is common to rosters with the same
local plan and charge, even if the other copies fail their tests. -/
theorem realCopyFactor_transport (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (cols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cols' : ∀ j : Fin q.length, 0 < q[j].shape.columns)
    (hPlan : p[i] = q[mbqcOriginalRosterGeometryCopies h i]) (hReal : p[i].shape.trapColor = none)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (v : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hCharge : mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge)
    (frame : ℕ → Bool) (d : MBQCOriginalDecodedWords r.width 0 r.count) :
    let j := mbqcOriginalRosterGeometryCopies h i
    let t := r.transport h
    let d' := cast (r.decodedWords_geometry h) d
    let E := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    ∀ x : Fin p[i].shape.rows → Bool,
      r.copyFactor cols frame u i (r.splitRecord d i,x) =
        t.copyFactor cols' frame v j (t.splitRecord d' j,x ∘ E.symm) := by
  intro j t d' E x
  have hReal' : q[j].shape.trapColor = none :=
    (congrArg (fun plan : MBQCCopyPlan => plan.shape.trapColor) hPlan).symm.trans hReal
  rw [r.copyFactor_onRealWord cols i hReal frame u d x,t.copyFactor_onRealWord cols' j hReal' frame v d' (x ∘ E.symm)]
  exact congrFun (r.uncheckedTerminalCopy_transport_cast h i (cols i) (cols' j) hPlan hReal u v hCharge frame d) x

/-- Rebase a local graph record on the same chronological copy and row chart. -/
theorem copyRecord_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length) :
    r.CopyRecord i = (r.transport h).CopyRecord (mbqcOriginalRosterGeometryCopies h i) := by
  let t := r.transport h
  let j := mbqcOriginalRosterGeometryCopies h i
  let ht : r.count = t.count := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  have hWidth : ∀ k, r.width k = t.width k := mbqcOriginalRosterCuts_widthGeometry (S := S) h cap
    (fun i => p[i].choice.mode) (fun j => q[j].choice.mode) (fun k => nativePacketProverStep P (start+k))
  let letter := funext fun k => mbqcOriginalAddressedWord_geometry
    (mbqcOriginalGraphRecordOwner_geometry_iff h k i) (hWidth k)
  exact (congrArg (fun A => MBQCOriginalCopyChoices A 0 r.count) letter).trans
    (congrArg (MBQCOriginalCopyChoices (fun k => MBQCOriginalAddressedWord
      (mbqcOriginalGraphRecordOwner q) t.width k j) 0) ht)

private theorem addressedRecords_countCast {I : Type} (owner : ℕ → Option I) (m : ℕ → ℕ)
    {n n' : ℕ} (h : n = n') (hOwn : ∀ t, 0 ≤ t → t < 0+n → ∃ i, owner t = some i)
    (hOwn' : ∀ t, 0 ≤ t → t < 0+n' → ∃ i, owner t = some i)
    (d : MBQCOriginalDecodedWords m 0 n) (i : I) :
    let B (n : ℕ) := MBQCOriginalCopyChoices (fun t => MBQCOriginalAddressedWord owner m t i) 0 n
    let d' : MBQCOriginalDecodedWords m 0 n' := cast (congrArg (MBQCOriginalDecodedWords m 0) h) d
    @cast (B n) (B n') (congrArg B h) (mbqcOriginalAddressedRecords owner m 0 n hOwn d i) =
      (mbqcOriginalAddressedRecords owner m 0 n' hOwn' d' i : B n') := by
  subst n'
  rfl

/-- Splitting the unrestricted master reply commutes with the local
decoded-record chart on every physical copy. -/
theorem splitRecord_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (d : MBQCOriginalDecodedWords r.width 0 r.count) :
    let t := r.transport h
    let j := mbqcOriginalRosterGeometryCopies h i
    cast (r.copyRecord_geometry h i) (r.splitRecord d i) =
      t.splitRecord (cast (r.decodedWords_geometry h) d) j := by
  intro t j
  let ht : r.count = t.count := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  let own := mbqcOriginalGraphRecordOwner p
  let own' := mbqcOriginalGraphRecordOwner q
  let hP (k : ℕ) (_ : 0 ≤ k) (hk : k < 0+r.count) : ∃ i, own k = some i := by
    have hk' : k < r.count := by simpa only [Nat.zero_add] using hk
    exact ⟨mbqcOriginalEdgeCopy p hk',mbqcOriginalGraphRecordOwner_of_lt p hk'⟩
  let hQ (k : ℕ) (_ : 0 ≤ k) (hk : k < 0+t.count) : ∃ j, own' k = some j := by
    have hk' : k < t.count := by simpa only [Nat.zero_add] using hk
    exact ⟨mbqcOriginalEdgeCopy q hk',mbqcOriginalGraphRecordOwner_of_lt q hk'⟩
  let hBefore (k : ℕ) (lo : 0 ≤ k) (hi : k < 0+r.count) : ∃ j, own' k = some j := hQ k lo (ht ▸ hi)
  have hWidth : ∀ k, r.width k = t.width k := mbqcOriginalRosterCuts_widthGeometry (S := S) h cap
    (fun i => p[i].choice.mode) (fun j => q[j].choice.mode) (fun k => nativePacketProverStep P (start+k))
  let letters := funext fun k => mbqcOriginalAddressedWord_geometry
    (mbqcOriginalGraphRecordOwner_geometry_iff h k i) (hWidth k)
  let words := funext fun k => congrArg NativeMeasuredWord (hWidth k)
  let u := d.transport (fun t => cast (congrFun words t)) 0 r.count
  let castCount := congrArg (MBQCOriginalCopyChoices (fun k => MBQCOriginalAddressedWord own' t.width k j) 0) ht
  have hLetters : cast (congrArg (fun A => MBQCOriginalCopyChoices A 0 r.count) letters) (r.splitRecord d i) =
      mbqcOriginalAddressedRecords own' t.width 0 r.count hBefore u j := by
    exact (MBQCOriginalCopyChoices.transport_eq_cast letters 0 r.count (r.splitRecord d i)).symm.trans
      (mbqcOriginalAddressedRecords_geometry own own' r.width t.width i j
        (fun k => mbqcOriginalGraphRecordOwner_geometry_iff h k i) hWidth 0 r.count hP hBefore d)
  have hCount : cast (congrArg (MBQCOriginalDecodedWords t.width 0) ht) u = cast (r.decodedWords_geometry h) d := by
    rw [show u = cast (congrArg (fun A => MBQCOriginalCopyChoices A 0 r.count) words) d from
      MBQCOriginalCopyChoices.transport_eq_cast words 0 r.count d,cast_cast]
  let castLocal := congrArg (fun A => MBQCOriginalCopyChoices A 0 r.count) letters
  calc
    _ = cast castCount (cast castLocal (r.splitRecord d i)) := (cast_cast castLocal castCount (r.splitRecord d i)).symm
    _ = cast castCount (mbqcOriginalAddressedRecords own' t.width 0 r.count hBefore u j) := congrArg (cast castCount) hLetters
    _ = _ := (addressedRecords_countCast own' t.width ht hBefore hQ u j).trans
      (congrArg (fun d => t.splitRecord d j) hCount)

/-- On each real copy, unrestricted factor covariance holds on the
entire local basis and hence transports its full squared-norm mass. -/
theorem realCopyFactor_localTransport (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (cols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cols' : ∀ j : Fin q.length, 0 < q[j].shape.columns)
    (hPlan : p[i] = q[mbqcOriginalRosterGeometryCopies h i]) (hReal : p[i].shape.trapColor = none)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (v : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hCharge : mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge) (frame : ℕ → Bool) :
    let j := mbqcOriginalRosterGeometryCopies h i
    let t := r.transport h
    let E := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    ∀ (d : r.CopyRecord i) (x : Fin p[i].shape.rows → Bool),
      r.copyFactor cols frame u i (d,x) =
        t.copyFactor cols' frame v j (cast (r.copyRecord_geometry h i) d,x ∘ E.symm) := by
  intro j t E d x
  let empty := MBQCOriginalCopyChoices.ofFunction (fun k => (0 : NativeMeasuredWord (r.width k))) 0 r.count
  let table := Function.update (r.splitRecord empty) i d
  let word := r.splitRecord.symm table
  have hLocal : r.splitRecord word i = d :=
    (congrFun (r.splitRecord.apply_symm_apply table) i).trans (Function.update_self i d _)
  have hOther := r.splitRecord_geometry h i word
  have hFactor := r.realCopyFactor_transport h i cols cols' hPlan hReal u v hCharge frame word x
  rw [← hOther,hLocal] at hFactor
  exact hFactor

/-- The local clear basis transports both the original decoded record
and all graph output rows on the physical copy. -/
def recordedCopyBasis_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length) :
    r.RecordedCopyBasis i ≃ (r.transport h).RecordedCopyBasis (mbqcOriginalRosterGeometryCopies h i) :=
  (Equiv.cast (r.copyRecord_geometry h i)).prodCongr
    (Equiv.arrowCongr (finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))) (Equiv.refl Bool))

/-- Four-phase polarization on a fixed real copy is pointwise the same
on the two unrestricted local record bases. -/
theorem realPolarizedCopyVector_localTransport {J : Type*} [DecidableEq J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (copies : J ≃ Fin p.length)
    (cols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cols' : ∀ j : Fin q.length, 0 < q[j].shape.columns)
    (i : J) (hPlan : p[copies i] = q[mbqcOriginalRosterGeometryCopies h (copies i)])
    (hReal : p[copies i].shape.trapColor = none)
    (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
    (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hl : mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge)
    (hr : mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge)
    (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4) :
    let t := r.transport h
    let copies' := copies.trans (mbqcOriginalRosterGeometryCopies h)
    let L := copywisePolarizedVector support (fun k => r.copyVector cols l left (copies k))
      (fun k => r.copyVector cols b right (copies k)) phase
    let R := copywisePolarizedVector support (fun k => t.copyVector cols' l left' (copies' k))
      (fun k => t.copyVector cols' b right' (copies' k)) phase
    ∀ z : r.RecordedCopyBasis (copies i), (L i).ofLp z =
      (R i).ofLp (r.recordedCopyBasis_geometry h (copies i) z) := by
  intro t copies' L R z
  obtain ⟨d,x⟩ := z
  have hLeft := r.realCopyFactor_localTransport h (copies i) cols cols' hPlan hReal left left' hl l d x
  have hRight := r.realCopyFactor_localTransport h (copies i) cols cols' hPlan hReal right right' hr b d x
  by_cases hi : i ∈ support
  · simp only [L,R,copywisePolarizedVector,dif_pos hi,WithLp.ofLp_smul,WithLp.ofLp_add,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,copyVector]
    exact congrArg₂ (fun a c => (2⁻¹ : ℂ) * (a + zPhase (phase ⟨i,hi⟩) * c)) hLeft hRight
  · simp only [L,R,copywisePolarizedVector,dif_neg hi,copyVector,WithLp.ofLp_toLp]
    exact hLeft

/-- The same local polarized vector with its physical copy index. -/
theorem realPolarizedPhysicalCopyVector_localTransport {J : Type*} [DecidableEq J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (copies : J ≃ Fin p.length)
    (cols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cols' : ∀ j : Fin q.length, 0 < q[j].shape.columns)
    (i : Fin p.length) (hPlan : p[i] = q[mbqcOriginalRosterGeometryCopies h i]) (hReal : p[i].shape.trapColor = none)
    (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
    (left' right' : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hl : mbqcOriginalRosterGeometryCharacters h 0 left.charge = left'.charge)
    (hr : mbqcOriginalRosterGeometryCharacters h 0 right.charge = right'.charge)
    (l b : ℕ → Bool) (support : Finset J) (phase : support → Fin 4) :
    let t := r.transport h
    let copies' := copies.trans (mbqcOriginalRosterGeometryCopies h)
    let j := mbqcOriginalRosterGeometryCopies h i
    let u := copywisePolarizedVector support (fun k => r.copyVector cols l left (copies k))
      (fun k => r.copyVector cols b right (copies k)) phase
    let u' := copywisePolarizedVector support (fun k => t.copyVector cols' l left' (copies' k))
      (fun k => t.copyVector cols' b right' (copies' k)) phase
    let L := copies.piCongr (Z := fun k => EuclideanSpace ℂ (r.RecordedCopyBasis k)) (fun _ => Equiv.refl _) u
    let R := copies'.piCongr (Z := fun k => EuclideanSpace ℂ (t.RecordedCopyBasis k)) (fun _ => Equiv.refl _) u'
    ∀ z : r.RecordedCopyBasis i, (L i).ofLp z = (R j).ofLp (r.recordedCopyBasis_geometry h i z) := by
  obtain ⟨k,rfl⟩ := copies.surjective i
  intro t copies' j u u' L R z
  have hL : L (copies k) = u k := copies.piCongr_apply_apply
    (W := fun m => EuclideanSpace ℂ (r.RecordedCopyBasis (copies m)))
    (Z := fun m => EuclideanSpace ℂ (r.RecordedCopyBasis m)) (fun _ => Equiv.refl _) u k
  have hR : R (copies' k) = u' k := copies'.piCongr_apply_apply
    (W := fun m => EuclideanSpace ℂ (t.RecordedCopyBasis (copies' m)))
    (Z := fun m => EuclideanSpace ℂ (t.RecordedCopyBasis m)) (fun _ => Equiv.refl _) u' k
  change (L (copies k)).ofLp z = (R (copies' k)).ofLp (r.recordedCopyBasis_geometry h (copies k) z)
  rw [hL,hR]
  exact r.realPolarizedCopyVector_localTransport h copies cols cols' k hPlan hReal
    left right left' right' hl hr l b support phase z

end

end QSampVerif.MBQCOriginalRankedGraphRecord
