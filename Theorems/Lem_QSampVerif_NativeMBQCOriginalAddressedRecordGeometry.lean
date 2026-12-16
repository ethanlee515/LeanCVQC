import Theorems.Lem_QSampVerif_NativeMBQCOriginalAddressedRecords
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGeometry

set_option autoImplicit false

namespace QSampVerif

open NativeFixedTranscript Distillation CCZInjection
open scoped Classical

/-- The physical owner of each original graph clock is unchanged
under the public roster correspondence. -/
theorem mbqcOriginalGraphRecordOwner_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) :
    (mbqcOriginalGraphRecordOwner p k).map (mbqcOriginalRosterGeometryCopies h) = mbqcOriginalGraphRecordOwner q k := by
  have hTime : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q :=
    congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  by_cases hp : k < mbqcPlanEdgeRounds p
  · have hq : k < mbqcPlanEdgeRounds q := hTime ▸ hp
    rw [mbqcOriginalGraphRecordOwner_of_lt p hp,mbqcOriginalGraphRecordOwner_of_lt q hq,Option.map_some]
    exact congrArg some (mbqcOriginalRosterGeometry_edgeCopy h hp hq)
  · have hq : ¬ k < mbqcPlanEdgeRounds q := hTime ▸ hp
    simp only [mbqcOriginalGraphRecordOwner,dif_neg hp,dif_neg hq,Option.map_none]

/-- A given original copy owns the same literal graph clocks when its
dependently typed index is moved to another roster. -/
theorem mbqcOriginalGraphRecordOwner_geometry_iff {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length) :
    mbqcOriginalGraphRecordOwner p k = some i ↔
      mbqcOriginalGraphRecordOwner q k = some (mbqcOriginalRosterGeometryCopies h i) := by
  rw [← mbqcOriginalGraphRecordOwner_geometry h k]
  cases he : mbqcOriginalGraphRecordOwner p k with
  | none => simp only [Option.map_none,reduceCtorEq]
  | some j => simp only [Option.map_some,Option.some.injEq,Equiv.apply_eq_iff_eq]

/-- Change each actual chronological reply to its corresponding
coordinate in another physical chart. -/
def MBQCOriginalCopyChoices.transport {A B : ℕ → Type} (letter : ∀ j, A j → B j) :
    ∀ k h, MBQCOriginalCopyChoices A k h → MBQCOriginalCopyChoices B k h
  | _,0,_ => ()
  | k,h+1,(x,xs) => (letter k x, transport letter (k+1) h xs)

/-- A family equality reindexes the entire chronological word by the
same cast as the letter-by-letter chart. -/
theorem MBQCOriginalCopyChoices.transport_eq_cast {A B : ℕ → Type} (e : A = B) (k h : ℕ)
    (d : MBQCOriginalCopyChoices A k h) :
    d.transport (fun t => cast (congrFun e t)) k h = cast (congrArg (fun C => MBQCOriginalCopyChoices C k h) e) d := by
  subst B
  induction h generalizing k with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ h ih =>
    obtain ⟨x,xs⟩ := d
    exact Prod.ext rfl (ih (k+1) xs)

/-- The chronological width and the owning copy determine the same
single-copy record coordinate in both public charts. -/
theorem mbqcOriginalAddressedWord_geometry {I J : Type} {owner : ℕ → Option I} {owner' : ℕ → Option J}
    {m m' : ℕ → ℕ} {k : ℕ} {i : I} {j : J}
    (hOwn : owner k = some i ↔ owner' k = some j) (hWidth : m k = m' k) :
    MBQCOriginalAddressedWord owner m k i = MBQCOriginalAddressedWord owner' m' k j := by
  by_cases h : owner k = some i
  · exact (if_pos h).trans ((congrArg NativeMeasuredWord hWidth).trans (if_pos (hOwn.mp h)).symm)
  · have hn : ¬ owner' k = some j := fun h' => h (hOwn.mpr h')
    exact (if_neg h).trans (if_neg hn).symm

/-- Splitting a complete decoded reply into its owning copy commutes
with the public width and ownership correspondence. -/
theorem mbqcOriginalAddressedWord_split_geometry {I J : Type} {owner : ℕ → Option I} {owner' : ℕ → Option J}
    {m m' : ℕ → ℕ} {k : ℕ} {i i₀ : I} {j j₀ : J}
    (hi₀ : owner k = some i₀) (hj₀ : owner' k = some j₀)
    (hOwn : owner k = some i ↔ owner' k = some j) (hWidth : m k = m' k) (d : NativeMeasuredWord (m k)) :
    cast (mbqcOriginalAddressedWord_geometry hOwn hWidth) (mbqcOriginalAddressedWord_split owner m k i₀ hi₀ d i) =
      mbqcOriginalAddressedWord_split owner' m' k j₀ hj₀ (cast (congrArg NativeMeasuredWord hWidth) d) j := by
  by_cases hi : owner k = some i
  · have hj := hOwn.mp hi
    have ei : i = i₀ := Option.some.inj (hi.symm.trans hi₀)
    have ej : j = j₀ := Option.some.inj (hj.symm.trans hj₀)
    subst i₀ j₀
    rw [mbqcOriginalAddressedWord_split_focus,mbqcOriginalAddressedWord_split_focus]
    simp only [Equiv.cast_apply,cast_cast]
  · have hj := fun hp => hi (hOwn.mpr hp)
    apply (Equiv.cast (if_neg hj : MBQCOriginalAddressedWord owner' m' k j = Unit)).injective
    exact Subsingleton.elim _ _

/-- Selecting one addressed copy commutes with reindexing the complete
chronological decoded word. -/
theorem mbqcOriginalAddressedRecords_geometry {I J : Type} (owner : ℕ → Option I) (owner' : ℕ → Option J)
    (m m' : ℕ → ℕ) (i : I) (j : J)
    (hOwn : ∀ k, owner k = some i ↔ owner' k = some j) (hWidth : ∀ k, m k = m' k)
    (k h : ℕ) (hp : ∀ t, k ≤ t → t < k+h → ∃ a, owner t = some a)
    (hq : ∀ t, k ≤ t → t < k+h → ∃ a, owner' t = some a) (d : MBQCOriginalDecodedWords m k h) :
    (mbqcOriginalAddressedRecords owner m k h hp d i).transport
      (fun t => cast (mbqcOriginalAddressedWord_geometry (hOwn t) (hWidth t))) k h =
      mbqcOriginalAddressedRecords owner' m' k h hq
        (d.transport (fun t => cast (congrArg NativeMeasuredWord (hWidth t))) k h) j := by
  induction h generalizing k with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ h ih =>
    obtain ⟨d,ds⟩ := d
    let p₀ := hp k le_rfl (by omega)
    let q₀ := hq k le_rfl (by omega)
    let rp := fun t (ht : k+1 ≤ t) (ht' : t < k+1+h) => hp t (by omega) (by omega)
    let rq := fun t (ht : k+1 ≤ t) (ht' : t < k+1+h) => hq t (by omega) (by omega)
    exact Prod.ext (mbqcOriginalAddressedWord_split_geometry p₀.choose_spec q₀.choose_spec (hOwn k) (hWidth k) d)
      (ih (k+1) rp rq ds)

/-- A copy's full addressed run commutes with local state transport
whenever its actual one-clock updates commute. -/
theorem mbqcOriginalAddressedRecordRun_transport {I J : Type} {X : ℕ → I → Type*}
    {Y : ℕ → J → Type*}
    (owner : ℕ → Option I) (owner' : ℕ → Option J) (m m' : ℕ → ℕ)
    (step : ∀ k i, X k i → MBQCOriginalAddressedWord owner m k i → X (k+1) i)
    (step' : ∀ k j, Y k j → MBQCOriginalAddressedWord owner' m' k j → Y (k+1) j)
    (i : I) (j : J)
    (letter : ∀ k, MBQCOriginalAddressedWord owner m k i → MBQCOriginalAddressedWord owner' m' k j)
    (state : ∀ k, X k i → Y k j)
    (k h : ℕ)
    (hStep : ∀ t, k ≤ t → t < k+h → ∀ u d, state (t+1) (step t i u d) = step' t j (state t u) (letter t d))
    (d : MBQCOriginalCopyChoices (fun k => MBQCOriginalAddressedWord owner m k i) k h)
    (u : X k i) :
    state _ (mbqcOriginalAddressedRecordRun owner m step i k h d u) =
      mbqcOriginalAddressedRecordRun owner' m' step' j k h (d.transport letter k h) (state k u) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨d,ds⟩ := d
    simp only [mbqcOriginalAddressedRecordRun,MBQCOriginalCopyChoices.transport]
    have tail t (hFrom : k+1 ≤ t) (hBefore : t < k+1+h) := hStep t (by omega) (by omega)
    exact (ih (k+1) tail ds (step k i u d)).trans (congrArg _ (hStep k le_rfl (by omega) u d))

end QSampVerif
