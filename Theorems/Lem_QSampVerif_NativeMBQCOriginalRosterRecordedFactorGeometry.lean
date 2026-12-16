import Theorems.Lem_QSampVerif_NativeMBQCOriginalAddressedRecordGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorRecords
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentHistoryGeometry

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev I (p : List MBQCCopyPlan) := Fin p.length
private abbrev W {n k : ℕ} {p : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut p S k s) := NativeMeasuredWord D.width

private theorem recordedFactor_atActive {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (p : List MBQCCopyPlan) (hp : k < mbqcPlanEdgeRounds p) (cap : ℕ) (mp : I p → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts p S cap mp step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts p S cap mp step j) × W (mbqcOriginalRosterCuts p S cap mp step j))
    (bit : ℕ → Bool) :
    let i := mbqcOriginalEdgeCopy p hp
    let D := mbqcOriginalRosterCuts p S cap mp step k
    let L := mbqcOriginalRosterCutAt p S hp cap mp (step k)
    let hCut : D = L := mbqcOriginalRosterCuts_eq_cutAt p hp cap mp step
    let hWord : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p)
        (fun j => (mbqcOriginalRosterCuts p S cap mp step j).width) k i = W D :=
      if_pos (mbqcOriginalGraphRecordOwner_of_lt p hp)
    ∀ (v : MBQCOriginalCopyFactor p k i)
      (d : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p)
        (fun j => (mbqcOriginalRosterCuts p S cap mp step j).width) k i),
      mbqcOriginalRecordedFactorAdvance p cap mp step raw angle pauli bit k i v d =
        mbqcOriginalRosterActiveFactor p hp cap mp (step k) (raw k)
          (cast (congrArg MBQCOriginalRosterCut.Angle hCut) (angle k))
          (cast (congrArg W hCut) (pauli k).1,cast (congrArg W hCut) (pauli k).2)
          (cast (congrArg W hCut) (cast hWord d)) (bit k) v := by
  intro i D L hCut hWord v d
  unfold mbqcOriginalRecordedFactorAdvance
  simp only [dif_pos hp]
  rw [dif_pos (show i = mbqcOriginalEdgeCopy p hp from rfl)]
  rfl

private theorem cast_pair {A B A' B' : Type} (e : A = B) (f : A' = B')
    (a : A) (b : A') (h : HEq a b) : HEq (cast e a) (cast f b) := by
  subst B B'
  exact h

/-- One recorded original clock transports the clear factor of this copy
using only its own mode on addressed clocks and its exact public reply. -/
theorem mbqcOriginalRecordedFactorAdvance_geometry {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q)
    (cap : ℕ) (mp : I p → ℕ → ℕ → MBQCHorizontalMode) (mq : I q → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (i : I p) (j : I q) (index : mbqcOriginalRosterGeometryCopies h i = j)
    (hMode : mp i = mq j) (bit : ℕ → Bool) :
    let L := mbqcOriginalRosterCuts p S cap mp step
    let R := mbqcOriginalRosterCuts q S cap mq step
    ∀ (a : ∀ t, (L t).Angle) (a' : ∀ t, (R t).Angle)
      (pauli : ∀ t, W (L t) × W (L t)) (pauli' : ∀ t, W (R t) × W (R t))
      (d : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p) (fun t => (L t).width) k i)
      (d' : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner q) (fun t => (R t).width) k j),
    HEq (a k) (a' k) → HEq (pauli k).1 (pauli' k).1 → HEq (pauli k).2 (pauli' k).2 → HEq d d' →
    ∀ (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k j),
    cast (congrArg (MBQCOriginalCopyFactor q k) index) (mbqcOriginalRosterGeometryFactor h k i v) = w →
    cast (congrArg (MBQCOriginalCopyFactor q (k+1)) index)
      (mbqcOriginalRosterGeometryFactor h (k+1) i (mbqcOriginalRecordedFactorAdvance p cap mp step raw a pauli bit k i v d)) =
      mbqcOriginalRecordedFactorAdvance q cap mq step raw a' pauli' bit k j w d' := by
  intro L R a a' pauli pauli' d d' ha hq₁ hq₂ hd v w hStart
  by_cases hi : i = mbqcOriginalEdgeCopy p hp
  · subst i
    have hj : j = mbqcOriginalEdgeCopy q hq :=
      index.symm.trans (mbqcOriginalRosterGeometry_edgeCopy h hp hq)
    subst hj
    rw [recordedFactor_atActive p hp,recordedFactor_atActive q hq]
    let L₀ := mbqcOriginalRosterCutAt p S hp cap mp (step k)
    let R₀ := mbqcOriginalRosterCutAt q S hq cap mq (step k)
    let lp : L k = L₀ := mbqcOriginalRosterCuts_eq_cutAt p hp cap mp step
    let rq : R k = R₀ := mbqcOriginalRosterCuts_eq_cutAt q hq cap mq step
    let ea := mbqcOriginalRosterEdgeAngle_geometry (S := S) h hp hq cap mp mq (step k)
    let ew := mbqcOriginalRosterEdgeWord_geometry (S := S) h hp hq cap mp mq (step k)
    let leftOwned : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p) (fun t => (L t).width) k
        (mbqcOriginalEdgeCopy p hp) = W (L k) := if_pos (mbqcOriginalGraphRecordOwner_of_lt p hp)
    let rightOwned : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner q) (fun t => (R t).width) k
        (mbqcOriginalEdgeCopy q hq) = W (R k) := if_pos (mbqcOriginalGraphRecordOwner_of_lt q hq)
    have aa : ea (cast (congrArg MBQCOriginalRosterCut.Angle lp) (a k)) =
        cast (congrArg MBQCOriginalRosterCut.Angle rq) (a' k) :=
      (Equiv.cast_eq_iff_heq _).2 (cast_pair _ _ _ _ ha)
    have pp₁ : ew (cast (congrArg W lp) (pauli k).1) = cast (congrArg W rq) (pauli' k).1 :=
      (Equiv.cast_eq_iff_heq _).2 (cast_pair _ _ _ _ hq₁)
    have pp₂ : ew (cast (congrArg W lp) (pauli k).2) = cast (congrArg W rq) (pauli' k).2 :=
      (Equiv.cast_eq_iff_heq _).2 (cast_pair _ _ _ _ hq₂)
    have dd : ew (cast (congrArg W lp) (cast leftOwned d)) = cast (congrArg W rq) (cast rightOwned d') :=
      (Equiv.cast_eq_iff_heq _).2 (cast_pair _ _ _ _ (cast_pair leftOwned rightOwned d d' hd))
    let e := mbqcOriginalRosterGeometry_edgeCopy h hp hq
    rw [← aa,← pp₁,← pp₂,← dd]
    have input := (mbqcOriginalRosterGeometryFactor_at_eq h k _ _ e v w).mp hStart
    refine (mbqcOriginalRosterGeometryFactor_at_eq h (k+1) _ _ e _ _).mpr ?_
    exact mbqcOriginalRosterActiveFactor_geometry h hp hq cap mp mq hMode (step k) (raw k) v w
      input.1 input.2 _ _ _ _
  · have hj : j ≠ mbqcOriginalEdgeCopy q hq :=
      fun hj => hi ((mbqcOriginalRosterGeometryCopies h).injective
        (index.trans (hj.trans (mbqcOriginalRosterGeometry_edgeCopy h hp hq).symm)))
    subst j
    simp only [mbqcOriginalRecordedFactorAdvance,dif_pos hp,dif_pos hq,dif_neg hi,dif_neg hj]
    have input := (mbqcOriginalRosterGeometryFactor_eq h k i v w).mp hStart
    exact (mbqcOriginalRosterGeometryFactor_eq h (k+1) i _ _).mpr
      (mbqcOriginalRosterIdleFactor_geometry h hp hq i hi hj v w input.1 input.2)

/-- The unchecked clear column at the actual terminal row bank is
local to its copy's initial state, instructions and decoded replies. -/
theorem mbqcOriginalRosterRecordedTerminalUnchecked_geometry {n count : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (geo : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : count = mbqcPlanEdgeRounds p) (hq : count = mbqcPlanEdgeRounds q)
    (cap : ℕ) (mp : I p → ℕ → ℕ → MBQCHorizontalMode) (mq : I q → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (i : I p) (hMode : mp i = mq (mbqcOriginalRosterGeometryCopies geo i))
    (hpCol : 0 < p[i].shape.columns) (hqCol : 0 < q[mbqcOriginalRosterGeometryCopies geo i].shape.columns)
    (bit : ℕ → Bool) :
    let L := mbqcOriginalRosterCuts p S cap mp step
    let R := mbqcOriginalRosterCuts q S cap mq step
    let m := fun t => (L t).width
    let m' := fun t => (R t).width
    let hWidth := mbqcOriginalRosterCuts_widthGeometry (S := S) geo cap mp mq step
    let hP : ∀ t, 0 ≤ t → t < 0+count → ∃ a, mbqcOriginalGraphRecordOwner p t = some a :=
      fun t _ h => ⟨mbqcOriginalEdgeCopy p (hp ▸ (Nat.zero_add count ▸ h)),
        mbqcOriginalGraphRecordOwner_of_lt p (hp ▸ (Nat.zero_add count ▸ h))⟩
    let hQ : ∀ t, 0 ≤ t → t < 0+count → ∃ a, mbqcOriginalGraphRecordOwner q t = some a :=
      fun t _ h => ⟨mbqcOriginalEdgeCopy q (hq ▸ (Nat.zero_add count ▸ h)),
        mbqcOriginalGraphRecordOwner_of_lt q (hq ▸ (Nat.zero_add count ▸ h))⟩
    ∀ (a : ∀ t, (L t).Angle) (a' : ∀ t, (R t).Angle)
      (pauli : ∀ t, W (L t) × W (L t)) (pauli' : ∀ t, W (R t) × W (R t))
      (d : MBQCOriginalDecodedWords m 0 count),
    (∀ t < count, HEq (a t) (a' t) ∧ HEq (pauli t).1 (pauli' t).1 ∧ HEq (pauli t).2 (pauli' t).2) →
    ∀ (v : MBQCOriginalCopyFactor p 0 i) (w : MBQCOriginalCopyFactor q 0 (mbqcOriginalRosterGeometryCopies geo i)),
    mbqcOriginalRosterGeometryFactor geo 0 i v = w →
    let j := mbqcOriginalRosterGeometryCopies geo i
    let d' := d.transport (fun t => cast (congrArg NativeMeasuredWord (hWidth t))) 0 count
    let V := mbqcOriginalAddressedRecordRun (mbqcOriginalGraphRecordOwner p) m
      (mbqcOriginalRecordedFactorAdvance p cap mp step raw a pauli bit) i 0 count
      (mbqcOriginalAddressedRecords (mbqcOriginalGraphRecordOwner p) m 0 count hP d i) v
    let Z := mbqcOriginalAddressedRecordRun (mbqcOriginalGraphRecordOwner q) m'
      (mbqcOriginalRecordedFactorAdvance q cap mq step raw a' pauli' bit) j 0 count
      (mbqcOriginalAddressedRecords (mbqcOriginalGraphRecordOwner q) m' 0 count hQ d' j) w
    let row := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions geo i))
    mbqcOriginalRosterTerminalCopyFactor p (by simpa only [physicalReadPathEnd_eq_add,Nat.zero_add,hp] using
      (le_rfl : mbqcPlanEdgeRounds p ≤ mbqcPlanEdgeRounds p)) i hpCol V =
      mbqcOriginalRosterTerminalCopyFactor q (by simpa only [physicalReadPathEnd_eq_add,Nat.zero_add,hq] using
        (le_rfl : mbqcPlanEdgeRounds q ≤ mbqcPlanEdgeRounds q)) j hqCol Z ∘
        Equiv.arrowCongr row (Equiv.refl Bool) := by
  intro L R m m' hWidth hP hQ a a' pauli pauli' d hPublic v w hStart j d' V Z row
  let owner := mbqcOriginalGraphRecordOwner p
  let owner' := mbqcOriginalGraphRecordOwner q
  let on := mbqcOriginalGraphRecordOwner_geometry_iff geo
  let letter (t : ℕ) : MBQCOriginalAddressedWord owner m t i → MBQCOriginalAddressedWord owner' m' t j :=
    cast (mbqcOriginalAddressedWord_geometry (m := m) (m' := m') (on t i) (hWidth t))
  let state (t : ℕ) := mbqcOriginalRosterGeometryFactor geo t i
  let next := mbqcOriginalRecordedFactorAdvance p cap mp step raw a pauli bit
  let next' := mbqcOriginalRecordedFactorAdvance q cap mq step raw a' pauli' bit
  have hStep t (_ : 0 ≤ t) (ht : t < 0+count)
      (v₀ : MBQCOriginalCopyFactor p t i) (r : MBQCOriginalAddressedWord owner m t i) :
      state (t+1) (next t i v₀ r) = next' t j (state t v₀) (letter t r) := by
    have ht' : t < count := by simpa only [Nat.zero_add] using ht
    obtain ⟨ha,h₁,h₂⟩ := hPublic t ht'
    exact mbqcOriginalRecordedFactorAdvance_geometry geo (hp ▸ ht') (hq ▸ ht') cap mp mq step raw i j rfl
      hMode bit a a' pauli pauli' r (letter t r) ha h₁ h₂ (cast_heq _ _).symm v₀ (state t v₀) rfl
  have run := mbqcOriginalAddressedRecordRun_transport owner owner' m m' next next' i j letter state
    0 count hStep (mbqcOriginalAddressedRecords owner m 0 count hP d i) v
  have hRecords := mbqcOriginalAddressedRecords_geometry owner owner' m m' i j (fun t => on t i) hWidth
    0 count hP hQ d
  have hRun : state _ V = Z := by
    exact run.trans (congrArg₂ (mbqcOriginalAddressedRecordRun owner' m' next' j 0 count) hRecords hStart)
  exact mbqcOriginalRosterTerminalCopyFactor_geometry geo _ _ i hpCol hqCol V Z hRun

end

end QSampVerif
