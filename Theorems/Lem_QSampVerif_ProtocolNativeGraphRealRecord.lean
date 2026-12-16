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

end

end QSampVerif.MBQCOriginalRankedGraphRecord
