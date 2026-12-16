import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorAdvance
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCopyFactors
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalGeometry

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix

noncomputable section

private abbrev C (p : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds p) := mbqcOriginalEdgeCopy p hk
private abbrev clock (p : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes p) k).2
private abbrev Local (p : List MBQCCopyPlan) (i : Fin p.length) (r : ℕ) :=
  MBQCOriginalLiveVertex p[i].shape.rows p[i].shape.columns ((brickworkEdges p[i].shape.rows p[i].shape.columns).take r)
private abbrev W {n k : ℕ} {p : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut p S k s) := NativeMeasuredWord D.width

/-- Move a local column and its charge along the common live chart. -/
def mbqcOriginalRosterGeometryFactor {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length)
    (v : MBQCOriginalCopyFactor p k i) : MBQCOriginalCopyFactor q k (mbqcOriginalRosterGeometryCopies h i) :=
  let E := mbqcOriginalRosterGeometryVertex h k i
  ⟨v.clear ∘ (Equiv.arrowCongr E (Equiv.refl Bool)).symm,v.charge ∘ E.symm⟩

theorem mbqcOriginalRosterGeometryFactor_eq {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length)
    (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k (mbqcOriginalRosterGeometryCopies h i)) :
    let E := mbqcOriginalRosterGeometryVertex h k i
    mbqcOriginalRosterGeometryFactor h k i v = w ↔
      v.clear = w.clear ∘ Equiv.arrowCongr E (Equiv.refl Bool) ∧ v.charge = w.charge ∘ E := by
  intro E
  let B := Equiv.arrowCongr E (Equiv.refl Bool)
  constructor
  · intro he
    constructor
    · funext x
      exact (congrArg v.clear (B.symm_apply_apply x)).symm.trans
        (congrFun (congrArg MBQCOriginalCopyFactor.clear he) (B x))
    · funext x
      exact (congrArg v.charge (E.symm_apply_apply x)).symm.trans
        (congrFun (congrArg MBQCOriginalCopyFactor.charge he) (E x))
  · rintro ⟨hClear,hCharge⟩
    obtain ⟨ψ,χ⟩ := w
    change MBQCOriginalCopyFactor.mk _ _ = _
    apply congrArg₂ MBQCOriginalCopyFactor.mk
    · funext x
      exact (congrFun hClear (B.symm x)).trans (congrArg ψ (B.apply_symm_apply x))
    · funext x
      exact (congrFun hCharge (E.symm x)).trans (congrArg χ (E.apply_symm_apply x))

theorem mbqcOriginalRosterGeometryFactor_at_eq {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length) (j : Fin q.length)
    (e : mbqcOriginalRosterGeometryCopies h i = j) (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k j) :
    let E := (mbqcOriginalRosterGeometryVertex h k i).trans (Equiv.cast (congrArg (MBQCOriginalRosterVertex q k) e))
    cast (congrArg (MBQCOriginalCopyFactor q k) e) (mbqcOriginalRosterGeometryFactor h k i v) = w ↔
      v.clear = w.clear ∘ Equiv.arrowCongr E (Equiv.refl Bool) ∧ v.charge = w.charge ∘ E := by
  subst j
  exact mbqcOriginalRosterGeometryFactor_eq h k i v w

private def focusBefore (p : List MBQCCopyPlan) {k : ℕ} (hp : k < mbqcPlanEdgeRounds p) :
    MBQCOriginalRosterVertex p k (C p hp) ≃ Local p (C p hp) (clock p k) :=
  Equiv.cast (congrArg (Local p (C p hp)) (mbqcOriginalCopyProgress_current p hp).1)

private def focusAfter (p : List MBQCCopyPlan) {k : ℕ} (hp : k < mbqcPlanEdgeRounds p) :
    MBQCOriginalRosterVertex p (k+1) (C p hp) ≃ Local p (C p hp) (clock p k+1) :=
  Equiv.cast (congrArg (Local p (C p hp)) (mbqcOriginalCopyProgress_current p hp).2)

def mbqcOriginalRosterAddressedVertex {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    {k : ℕ} (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (t : ℕ) :
    MBQCOriginalRosterVertex p t (C p hp) ≃ MBQCOriginalRosterVertex q t (C q hq) :=
  (mbqcOriginalRosterGeometryVertex h t (C p hp)).trans
    (Equiv.cast (congrArg (MBQCOriginalRosterVertex q t) (mbqcOriginalRosterGeometry_edgeCopy h hp hq)))

private theorem cast_chain {A B C D : Type} (e : A = B) (f : B = C) (g : C = D) (h : A = D) :
    (Equiv.cast e).trans ((Equiv.cast f).trans (Equiv.cast g)) = Equiv.cast h := by
  subst B C D
  rfl

private theorem activeVertex_before {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) :
    let dim := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    let E := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst dim) (congrArg Prod.snd dim)
      (mbqcOriginalRosterEdgeClock_geometry h (k := k))
    (focusBefore p hp).trans (E.trans (focusBefore q hq).symm) = mbqcOriginalRosterAddressedVertex h hp hq k := by
  intro dim E
  simp only [focusBefore,E,mbqcOriginalCopyLiveGeometry,mbqcOriginalRosterAddressedVertex,mbqcOriginalRosterGeometryVertex,
    ← Equiv.cast_symm,← Equiv.cast_trans]
  exact cast_chain _ _ _ _

private theorem activeVertex_after {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) :
    let dim := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    let E := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst dim) (congrArg Prod.snd dim)
      (congrArg Nat.succ (mbqcOriginalRosterEdgeClock_geometry h (k := k)))
    (focusAfter p hp).trans (E.trans (focusAfter q hq).symm) = mbqcOriginalRosterAddressedVertex h hp hq (k+1) := by
  intro dim E
  simp only [focusAfter,E,mbqcOriginalCopyLiveGeometry,mbqcOriginalRosterAddressedVertex,mbqcOriginalRosterGeometryVertex,
    ← Equiv.cast_symm,← Equiv.cast_trans]
  exact cast_chain _ _ _ _

/-- The active copy clear column and source charge are transported by
the public local edge chart on the same mode and decoded value. -/
theorem mbqcOriginalRosterActiveFactor_geometry {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (cap : ℕ)
    (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (hMode : mp (C p hp) = mq (C q hq)) (s : RoundStep n) (raw : Qubits s.outW.length)
    (v : MBQCOriginalCopyFactor p k (C p hp)) (w : MBQCOriginalCopyFactor q k (C q hq)) :
    let val := mbqcOriginalRosterAddressedVertex h hp hq k
    let val' := mbqcOriginalRosterAddressedVertex h hp hq (k+1)
    let before := Equiv.arrowCongr val (Equiv.refl Bool)
    let after := Equiv.arrowCongr val' (Equiv.refl Bool)
    v.clear = w.clear ∘ before → v.charge = w.charge ∘ val →
    let L := mbqcOriginalRosterCutAt p S hp cap mp s
    let angle := mbqcOriginalRosterEdgeAngle_geometry (S := S) h hp hq cap mp mq s
    let word := mbqcOriginalRosterEdgeWord_geometry (S := S) h hp hq cap mp mq s
    ∀ (a : L.Angle) (pauli : W L × W L) (d : W L) (bit : Bool),
    let V := mbqcOriginalRosterActiveFactor p hp cap mp s raw a pauli d bit v
    let Z := mbqcOriginalRosterActiveFactor q hq cap mq s raw (angle a) (word pauli.1,word pauli.2) (word d) bit w
    V.clear = Z.clear ∘ after ∧ V.charge = Z.charge ∘ val' := by
  intro val val' before after hClear hCharge L angle word a pauli d bit V Z
  let dim := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
  let hr := congrArg Prod.fst dim
  let hc := congrArg Prod.snd dim
  let ht := mbqcOriginalRosterEdgeClock_geometry h (k := k)
  let E := mbqcOriginalCopyLiveGeometry hr hc ht
  let E' := mbqcOriginalCopyLiveGeometry hr hc (congrArg Nat.succ ht)
  let i := C p hp
  let j := C q hq
  let U : MBQCOriginalCopyCoherentSide n p[i].shape.rows p[i].shape.columns Unit (clock p k) :=
    ⟨0,fun x => v.clear (x.1 ∘ focusBefore p hp),v.charge ∘ (focusBefore p hp).symm⟩
  let T : MBQCOriginalCopyCoherentSide n q[j].shape.rows q[j].shape.columns Unit (clock q k) :=
    ⟨0,fun x => w.clear (x.1 ∘ focusBefore q hq),w.charge ∘ (focusBefore q hq).symm⟩
  let e := (Equiv.arrowCongr E (Equiv.refl Bool)).prodCongr (Equiv.refl Unit)
  have chartIn : (focusBefore p hp).trans (E.trans (focusBefore q hq).symm) = val :=
    activeVertex_before h hp hq
  have chartOut : (focusAfter p hp).trans (E'.trans (focusAfter q hq).symm) = val' :=
    activeVertex_after h hp hq
  have hU : U.clear = T.clear ∘ e := by
    funext ⟨x,⟨⟩⟩
    refine (congrFun hClear (x ∘ focusBefore p hp)).trans ?_
    apply congrArg w.clear
    funext y
    change x (focusBefore p hp (val.symm y)) = _
    rw [← chartIn]
    change x (focusBefore p hp ((focusBefore p hp).symm (E.symm (focusBefore q hq y)))) = _
    exact congrArg x ((focusBefore p hp).apply_symm_apply _)
  have hC : U.charge = T.charge ∘ E := by
    funext x
    refine (congrFun hCharge ((focusBefore p hp).symm x)).trans (congrArg w.charge ?_)
    rw [← chartIn]
    change (focusBefore q hq).symm (E (focusBefore p hp ((focusBefore p hp).symm x))) = _
    rw [(focusBefore p hp).apply_symm_apply]
  let A := mbqcOriginalCopyAngles p[i].shape.rows p[i].shape.columns (clock p k) 1 (a,())
  let B := mbqcOriginalCopyAngles q[j].shape.rows q[j].shape.columns (clock q k) 1 (angle a,())
  let U' := mbqcOriginalCopyCoherentAdvance U cap s raw (mp i) A pauli d bit
  let T' := mbqcOriginalCopyCoherentAdvance T cap s raw (mq j) B (word pauli.1,word pauli.2) (word d) bit
  have hMode' : mp i = mq j := hMode
  have hClear' : U'.clear = T'.clear ∘ ((Equiv.arrowCongr E' (Equiv.refl Bool)).prodCongr (Equiv.refl Unit)) := by
    unfold U' T'
    rw [← hMode']
    exact mbqcOriginalCopyCoherentAdvance_clear_geometry hr hc ht (mbqcOriginalEdgeCopy_at p hp) U T cap s raw (mp i) a pauli d bit hU hC
  have hCharge' : U'.charge = T'.charge ∘ E' :=
    (mbqcOriginalCopyCoherentAdvance_geometry hr hc ht (mbqcOriginalEdgeCopy_at p hp) (Equiv.refl Unit) U T
      cap s raw (mp i) (mq j) a pauli d (word d) bit (by ext; rfl) hC).2
  constructor
  · funext x
    change U'.clear (x ∘ (focusAfter p hp).symm,()) = T'.clear ((after x) ∘ (focusAfter q hq).symm,())
    refine (congrFun hClear' (x ∘ (focusAfter p hp).symm,())).trans ?_
    apply congrArg T'.clear
    apply Prod.ext
    · funext y
      change x ((focusAfter p hp).symm (E'.symm y)) = x (val'.symm ((focusAfter q hq).symm y))
      rw [← chartOut]
      change x ((focusAfter p hp).symm (E'.symm y)) =
        x ((focusAfter p hp).symm (E'.symm (focusAfter q hq ((focusAfter q hq).symm y))))
      exact congrArg (fun v => x ((focusAfter p hp).symm (E'.symm v)))
        ((focusAfter q hq).apply_symm_apply y).symm
    · rfl
  · funext x
    change U'.charge (focusAfter p hp x) = T'.charge (focusAfter q hq (val' x))
    refine (congrFun hCharge' (focusAfter p hp x)).trans (congrArg T'.charge ?_)
    rw [← chartOut]
    change E' (focusAfter p hp x) = focusAfter q hq ((focusAfter q hq).symm (E' (focusAfter p hp x)))
    exact ((focusAfter q hq).apply_symm_apply _).symm

/-- At an idle clock the original live vertices and both fields of the
local clear factor commute with the common roster transport. -/
theorem mbqcOriginalRosterIdleFactor_geometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q)
    (i : Fin p.length) (hi : i ≠ C p hp) (hj : mbqcOriginalRosterGeometryCopies h i ≠ C q hq)
    (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k (mbqcOriginalRosterGeometryCopies h i)) :
    let E := mbqcOriginalRosterGeometryVertex h k i
    let E' := mbqcOriginalRosterGeometryVertex h (k+1) i
    v.clear = w.clear ∘ Equiv.arrowCongr E (Equiv.refl Bool) → v.charge = w.charge ∘ E →
    let V := mbqcOriginalRosterIdleFactor p hp i hi v
    let Z := mbqcOriginalRosterIdleFactor q hq (mbqcOriginalRosterGeometryCopies h i) hj w
    V.clear = Z.clear ∘ Equiv.arrowCongr E' (Equiv.refl Bool) ∧ V.charge = Z.charge ∘ E' := by
  intro E E' hClear hCharge V Z
  let j := mbqcOriginalRosterGeometryCopies h i
  let P := Equiv.cast (congrArg (Local p i) (mbqcOriginalCopyProgress_away p hp i hi))
  let Q := Equiv.cast (congrArg (Local q j) (mbqcOriginalCopyProgress_away q hq j hj))
  have hSquare : P.trans E = E'.trans Q := by
    simp only [P,Q,E,E',mbqcOriginalRosterGeometryVertex,← Equiv.cast_trans]
  constructor
  · funext x
    change v.clear (x ∘ P.symm) = w.clear ((x ∘ E'.symm) ∘ Q.symm)
    refine (congrFun hClear (x ∘ P.symm)).trans (congrArg w.clear ?_)
    funext y
    exact congrArg x (congrArg (fun e => e.symm y) hSquare)
  · funext x
    change v.charge (P x) = w.charge (Q (E' x))
    exact (congrFun hCharge (P x)).trans (congrArg w.charge (congrArg (fun e => e x) hSquare))

private theorem terminalGauge_fin_reindex {m n : ℕ} (h : m = n)
    (f : Fin m → MBQCOriginalKeyCharacter) (g : Fin n → MBQCOriginalKeyCharacter)
    (ψ : (Fin m → Bool) → ℂ) (φ : (Fin n → Bool) → ℂ) :
    let row := finCongr h
    let word := Equiv.arrowCongr row (Equiv.refl Bool)
    f = g ∘ row → ψ = φ ∘ word →
    mbqcOriginalTerminalCopyGauge f *ᵥ ψ = (mbqcOriginalTerminalCopyGauge g *ᵥ φ) ∘ word := by
  subst n
  intro row word hf hψ
  have hfg : f = g := hf
  have hψφ : ψ = φ := hψ
  exact congrArg₂ (fun charge clear => mbqcOriginalTerminalCopyGauge charge *ᵥ clear) hfg hψφ

/-- The terminal gauge of one original copy uses the same physical
row word after transporting its final clear field and source charge. -/
theorem mbqcOriginalRosterTerminalCopyFactor_geometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanEdgeRounds p ≤ k) (hq : mbqcPlanEdgeRounds q ≤ k)
    (i : Fin p.length) (hpCol : 0 < p[i].shape.columns)
    (hqCol : 0 < q[mbqcOriginalRosterGeometryCopies h i].shape.columns)
    (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k (mbqcOriginalRosterGeometryCopies h i))
    (hFactor : mbqcOriginalRosterGeometryFactor h k i v = w) :
    let row := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    mbqcOriginalRosterTerminalCopyFactor p hp i hpCol v =
      mbqcOriginalRosterTerminalCopyFactor q hq (mbqcOriginalRosterGeometryCopies h i) hqCol w ∘
        Equiv.arrowCongr row (Equiv.refl Bool) := by
  intro row
  let j := mbqcOriginalRosterGeometryCopies h i
  let E := mbqcOriginalRosterGeometryVertex h k i
  let P := mbqcOriginalRosterTerminalVertex p hp i hpCol
  let Q := mbqcOriginalRosterTerminalVertex q hq j hqCol
  have rows (x : MBQCOriginalRosterVertex p k i) : Q (E x) = row (P x) :=
    mbqcOriginalRosterGeometryTerminalVertex h hp hq i hpCol hqCol x
  obtain ⟨hc,hf⟩ := (mbqcOriginalRosterGeometryFactor_eq h k i v w).mp hFactor
  refine terminalGauge_fin_reindex (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    (v.charge ∘ P.symm) (w.charge ∘ Q.symm) (fun z => v.clear (z ∘ P)) (fun z => w.clear (z ∘ Q)) ?_ ?_
  · funext x
    refine (congrFun hf (P.symm x)).trans (congrArg w.charge (Q.injective ?_))
    exact (rows (P.symm x)).trans ((congrArg row (P.apply_symm_apply x)).trans (Q.apply_symm_apply _).symm)
  · funext z
    refine (congrFun hc (z ∘ P)).trans (congrArg w.clear ?_)
    funext x
    change z (P (E.symm x)) = z (row.symm (Q x))
    apply congrArg z
    apply row.injective
    exact ((rows (E.symm x)).symm.trans (congrArg Q (E.apply_symm_apply x))).trans (row.apply_symm_apply _).symm

end

end QSampVerif
