import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyGeometryCipher
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyRawHistory

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 10900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix

noncomputable section

universe u

private abbrev V (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- Equality of the physical local graph dimensions gives the exact
same original live-vertex coordinates at the common edge clock. -/
def mbqcOriginalCopyLiveGeometry {rows cols k rows' cols' k' : ℕ}
    (hr : rows = rows') (hc : cols = cols') (hk : k = k') : V rows cols k ≃ V rows' cols' k' :=
  Equiv.cast (by rw [hr,hc,hk])

/-- An original public angle uses only the physical local edge chart. -/
def mbqcOriginalCopyAngleGeometry {rows cols k rows' cols' k' : ℕ}
    (hr : rows = rows') (hc : cols = cols') (hk : k = k') :
    mbqcOriginalCopyPublicAngle rows cols k ≃ mbqcOriginalCopyPublicAngle rows' cols' k' :=
  Equiv.cast (by rw [hr,hc,hk])

/-- Preserve both letters of the public measured Pauli word at the same
original local graph edge. -/
def mbqcOriginalCopyMeasuredGeometry {rows cols k rows' cols' k' : ℕ}
    (hr : rows = rows') (hc : cols = cols') (hk : k = k') :
    NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) ≃
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows' cols' k') :=
  Equiv.cast (by rw [hr,hc,hk])

/-- One original graph edge has the same ciphertext and propagated
source characters after transporting the public angle, Pauli letters,
and full arbitrary spectator. The two decoded letters and clear inputs
can come from different private rank and color choices. -/
theorem mbqcOriginalCopyCoherentAdvance_geometry {n rows cols k rows' cols' k' : ℕ} {S T : Type u}
    [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (hr : rows = rows') (hc : cols = cols') (hk : k = k') (hEdge : k < (brickworkEdges rows cols).length)
    (E : S ≃ T) (left : MBQCOriginalCopyCoherentSide n rows cols S k)
    (right : MBQCOriginalCopyCoherentSide n rows' cols' T k')
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length) (mode mode' : ℕ → ℕ → MBQCHorizontalMode)
    (a : mbqcOriginalCopyPublicAngle rows cols k)
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) ×
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d' : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows' cols' k')) (b : Bool) :
    let before := (Equiv.arrowCongr (mbqcOriginalCopyLiveGeometry hr hc hk) (Equiv.refl Bool)).prodCongr E
    let after := (Equiv.arrowCongr (mbqcOriginalCopyLiveGeometry hr hc (congrArg Nat.succ hk)) (Equiv.refl Bool)).prodCongr E
    let letter := mbqcOriginalCopyMeasuredGeometry hr hc hk
    left.cipher = right.cipher.submatrix id before → left.charge = right.charge ∘ mbqcOriginalCopyLiveGeometry hr hc hk →
    let A := mbqcOriginalCopyAngles rows cols k 1 (a,())
    let B := mbqcOriginalCopyAngles rows' cols' k' 1 (mbqcOriginalCopyAngleGeometry hr hc hk a,())
    let L := mbqcOriginalCopyCoherentAdvance left cap s raw mode A q d b
    let R := mbqcOriginalCopyCoherentAdvance right cap s raw mode' B (letter q.1,letter q.2) d' b
    L.cipher = R.cipher.submatrix id after ∧ L.charge = R.charge ∘ mbqcOriginalCopyLiveGeometry hr hc (congrArg Nat.succ hk) := by
  subst rows' cols' k'
  intro before after letter hCipher hCharge A B L R
  have hCharge' : left.charge = right.charge := hCharge
  exact mbqcOriginalCopyCoherentAdvance_reindex E hEdge left right hCipher hCharge' cap s raw mode mode' A q d d' b

/-- The original local clear advance depends on the clear column and
source charge at the given instruction and decoded reply. -/
theorem mbqcOriginalCopyCoherentAdvance_clear_congr {n rows cols k : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (left right : MBQCOriginalCopyCoherentSide n rows cols S k)
    (hClear : left.clear = right.clear) (hCharge : left.charge = right.charge)
    (hEdge : k < (brickworkEdges rows cols).length)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (angle : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (pauli : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) ×
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)) (b : Bool) :
    (mbqcOriginalCopyCoherentAdvance left cap s raw mode angle pauli d b).clear =
      (mbqcOriginalCopyCoherentAdvance right cap s raw mode angle pauli d b).clear := by
  have h := List.getElem?_eq_getElem hEdge
  cases he : (brickworkEdges rows cols)[k] with
  | horizontal r c =>
    have hAt := h.trans (congrArg some he)
    rw [mbqcOriginalCopyCoherentAdvance_horizontal hAt,mbqcOriginalCopyCoherentAdvance_horizontal hAt]
    simp only [MBQCOriginalCopyCoherentSide.horizontal,hClear,hCharge]
  | vertical r c =>
    have hAt := h.trans (congrArg some he)
    rw [mbqcOriginalCopyCoherentAdvance_vertical hAt,mbqcOriginalCopyCoherentAdvance_vertical hAt]
    simp only [MBQCOriginalCopyCoherentSide.vertical,hClear]

/-- The clear part of a local graph edge commutes with transport of its
own live coordinates and the decoded Pauli letter. -/
theorem mbqcOriginalCopyCoherentAdvance_clear_geometry {n r c k r' c' k' : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (hr : r = r') (hc : c = c') (hk : k = k')
    (hEdge : k < (brickworkEdges r c).length)
    (u : MBQCOriginalCopyCoherentSide n r c S k) (v : MBQCOriginalCopyCoherentSide n r' c' S k')
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (a : mbqcOriginalCopyPublicAngle r c k)
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth r c k) ×
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth r c k))
    (d : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth r c k)) (b : Bool) :
    let E := mbqcOriginalCopyLiveGeometry hr hc hk
    let E' := mbqcOriginalCopyLiveGeometry hr hc (congrArg Nat.succ hk)
    let W := mbqcOriginalCopyMeasuredGeometry hr hc hk
    let before := (Equiv.arrowCongr E (Equiv.refl Bool)).prodCongr (Equiv.refl S)
    let after := (Equiv.arrowCongr E' (Equiv.refl Bool)).prodCongr (Equiv.refl S)
    u.clear = v.clear ∘ before → u.charge = v.charge ∘ E →
    let A := mbqcOriginalCopyAngles r c k 1 (a,())
    let B := mbqcOriginalCopyAngles r' c' k' 1 (mbqcOriginalCopyAngleGeometry hr hc hk a,())
    (mbqcOriginalCopyCoherentAdvance u cap s raw mode A q d b).clear =
      (mbqcOriginalCopyCoherentAdvance v cap s raw mode B (W q.1,W q.2) (W d) b).clear ∘ after := by
  subst r' c' k'
  intro E E' W before after hClear hCharge A B
  exact mbqcOriginalCopyCoherentAdvance_clear_congr u v hClear hCharge hEdge cap s raw mode A q d b

end

end QSampVerif
