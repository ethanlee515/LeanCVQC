import Theorems.Lem_QSampVerif_ProtocolOriginalGraphCCZPolarizedLocality
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphGeometryCompose
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedPathEquiv

set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 14500
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] preparationRosterPlans mbqcOriginalRosterCuts

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev ResourceRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

variable {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
  {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

private theorem decodedWord_cast_compare {A B C : Type} (h : A = B) (k : A = C) (g : B = C)
    (a : A) (b : B) (c : C) (hb : b = cast h a) (hc : c = cast k a) : c = cast g b := by
  subst B C
  exact hc.trans hb.symm

private theorem rosterRows_ext {p : List MBQCCopyPlan} {a b : Rows p}
    (hCopy : a.1.val = b.1.val) (hRow : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  have h : a = b := Fin.ext hCopy
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hRow)

/-- The CCZ clear columns coincide on two actual private rosters when
both read the same decoded and discarded words on the common graph chart. -/
def OriginalRosterGraphCCZCommonColumnsSpec {p : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hL : p.map MBQCCopyPlan.dimensions = (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hR : p.map MBQCCopyPlan.dimensions = (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (selected : ResourceRows v d jobs ↪ Rows p) : Prop :=
  let pL := Plans v d bits π jobs tapes
  let pR := Plans v d bits π' jobs tapes'
  let rL := master.transport hL
  let rR := master.transport hR
  let eL := mbqcOriginalRosterGeometryRows hL
  let eR := mbqcOriginalRosterGeometryRows hR
  ∀ (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (hsL : ∀ a, eL (selected a) = L.originalRosterTerminalByLeaf a)
    (hsR : ∀ a, eR (selected a) = R.originalRosterTerminalByLeaf a)
    (cp : ∀ i : Fin pL.length, 0 < pL[i].shape.columns) (cq : ∀ i : Fin pR.length, 0 < pR[i].shape.columns)
    (left right : MBQCOriginalRosterCoherentSide P.n p S 0)
    (leftL rightL : MBQCOriginalRosterCoherentSide P.n pL S 0)
    (leftR rightR : MBQCOriginalRosterCoherentSide P.n pR S 0),
    mbqcOriginalRosterGeometryCharacters hL 0 left.charge = leftL.charge →
    mbqcOriginalRosterGeometryCharacters hL 0 right.charge = rightL.charge →
    mbqcOriginalRosterGeometryCharacters hR 0 left.charge = leftR.charge →
    mbqcOriginalRosterGeometryCharacters hR 0 right.charge = rightR.charge →
    ∀ (l b : ℕ → Bool) (support : Finset (Fin p.length)) (phase : support → Fin 4)
      (word : MBQCOriginalDecodedWords master.width 0 master.count)
      (replyL : NativeFramedOutcomes rL.width rL.accepts 0 rL.count)
      (replyR : NativeFramedOutcomes rR.width rR.accepts 0 rR.count),
    (mbqcOriginalStrictRecordEquiv rL.width rL.accepts 0 rL.count replyL).val = cast (master.decodedWords_geometry hL) word →
    (mbqcOriginalStrictRecordEquiv rR.width rR.accepts 0 rR.count replyR).val = cast (master.decodedWords_geometry hR) word →
    ∀ (a : Drop selected → Bool) (leaf : PreparationRosterLeaf d jobs), jobs[leaf.1] = .ccz →
    L.originalRosterGraphPolarizedColumns rL (mbqcOriginalRosterGeometryCopies hL) cp leftL rightL l b support phase replyL
        (mbqcOriginalTerminalDiscardedWordsEquiv eL selected L.originalRosterTerminalByLeaf hsL a) leaf.1 leaf.2 =
      R.originalRosterGraphPolarizedColumns rR (mbqcOriginalRosterGeometryCopies hR) cq leftR rightR l b support phase replyR
        (mbqcOriginalTerminalDiscardedWordsEquiv eR selected R.originalRosterTerminalByLeaf hsR a) leaf.1 leaf.2

/-- Comparison of original CCZ clear columns through the common graph chart. -/
theorem originalRosterGraphCCZPolarizedColumn_onCommonChart {p : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hCode : π = π')
    (hL : p.map MBQCCopyPlan.dimensions = (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hR : p.map MBQCCopyPlan.dimensions = (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (selected : ResourceRows v d jobs ↪ Rows p) :
    OriginalRosterGraphCCZCommonColumnsSpec master L R hL hR selected := by
  delta OriginalRosterGraphCCZCommonColumnsSpec
  intro pL pR rL rR eL eR hSelect hsL hsR cp cq left right leftL rightL leftR rightR hlL hrL hlR hrR
    l b support phase word replyL replyR hWordL hWordR a leaf hKind
  let k := hL.symm.trans hR
  let e := mbqcOriginalRosterGeometryRows k
  have he : eL.trans e = eR := by
    apply Equiv.ext
    intro i
    exact rosterRows_ext rfl rfl
  have hs (i : ResourceRows v d jobs) :
      e (L.originalRosterTerminalByLeaf i) = R.originalRosterTerminalByLeaf i := by
    rw [← hsL i,← hsR i]
    exact congrFun (congrArg DFunLike.coe he) (selected i)
  have hChars (u : MBQCOriginalRosterCoherentSide P.n p S 0)
      (uL : MBQCOriginalRosterCoherentSide P.n pL S 0)
      (uR : MBQCOriginalRosterCoherentSide P.n pR S 0)
      (h₁ : mbqcOriginalRosterGeometryCharacters hL 0 u.charge = uL.charge)
      (h₂ : mbqcOriginalRosterGeometryCharacters hR 0 u.charge = uR.charge) :
      mbqcOriginalRosterGeometryCharacters k 0 uL.charge = uR.charge := by
    let leftE := mbqcOriginalRosterGeometryCharacters hL 0
    let crossE := mbqcOriginalRosterGeometryCharacters k 0
    let rightE := mbqcOriginalRosterGeometryCharacters hR 0
    have composed : leftE.trans crossE = rightE := mbqcOriginalRosterGeometryCharacters_trans 0 hL k
    have middle : crossE (leftE u.charge) = rightE u.charge := congrArg (fun E => E u.charge) composed
    exact ((congrArg crossE h₁.symm).trans middle).trans h₂
  let aL := mbqcOriginalTerminalDiscardedWordsEquiv eL selected L.originalRosterTerminalByLeaf hsL a
  let aR := mbqcOriginalTerminalDiscardedWordsEquiv eR selected R.originalRosterTerminalByLeaf hsR a
  have ha : mbqcOriginalTerminalDiscardedWordsEquiv e L.originalRosterTerminalByLeaf R.originalRosterTerminalByLeaf hs aL = aR := by
    have h := mbqcOriginalTerminalDiscardedWordsEquiv_trans eL e selected L.originalRosterTerminalByLeaf
      R.originalRosterTerminalByLeaf hsL hs
    have hCarry (E : Rows p ≃ Rows pR) (hE : E = eR)
        (hS : ∀ a, E (selected a) = R.originalRosterTerminalByLeaf a) :
        mbqcOriginalTerminalDiscardedWordsEquiv E selected R.originalRosterTerminalByLeaf hS a = aR := by
      subst E
      rfl
    exact (congrFun (congrArg DFunLike.coe h) a).trans (hCarry _ he _)
  let copiesL := mbqcOriginalRosterGeometryCopies hL
  let copiesR := mbqcOriginalRosterGeometryCopies hR
  have hc : copiesL.trans (mbqcOriginalRosterGeometryCopies k) = copiesR := by
    apply Equiv.ext
    intro i
    exact Fin.ext rfl
  have chargeL : mbqcOriginalRosterGeometryCharacters k 0 leftL.charge = leftR.charge :=
    hChars left leftL leftR hlL hlR
  have chargeR : mbqcOriginalRosterGeometryCharacters k 0 rightL.charge = rightR.charge :=
    hChars right rightL rightR hrL hrR
  have bridge (r : MBQCOriginalRankedGraphRecord P pR S cap start) (h : rL.transport k = r)
      (g : MBQCOriginalDecodedWords master.width 0 master.count = MBQCOriginalDecodedWords r.width 0 r.count)
      (reply : NativeFramedOutcomes r.width r.accepts 0 r.count)
      (hWord : (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count reply).val = cast g word) :
      L.originalRosterGraphPolarizedColumns rL copiesL cp leftL rightL l b support phase replyL aL leaf.1 leaf.2 =
        R.originalRosterGraphPolarizedColumns r copiesR cq leftR rightR l b support phase reply aR leaf.1 leaf.2 := by
    subst r
    have hWord' := decodedWord_cast_compare (master.decodedWords_geometry hL) g (rL.decodedWords_geometry k)
      word _ _ hWordL hWord
    have hLeaf := L.originalRosterGraphCCZPolarizedColumn_transport R hCode k hSelect hs leaf hKind rL copiesL cp cq
      leftL rightL leftR rightR chargeL chargeR
      l b support phase replyL reply hWord' aL
    exact hLeaf.trans (congrArg₂
      (fun E z => R.originalRosterGraphPolarizedColumns (rL.transport k) E cq leftR rightR l b support phase reply z
        leaf.1 leaf.2) hc ha)
  exact bridge rR (master.transport_trans hL k) (master.decodedWords_geometry hR) replyR hWordR

/-- The original CCZ graph faults on the master record are common to
all private rosters in the same disclosed selection. -/
theorem originalRosterGraphCCZFault_onCommonChart {p : List MBQCCopyPlan} {K : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hL : p.map MBQCCopyPlan.dimensions = (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hR : p.map MBQCCopyPlan.dimensions = (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (marks : Finset (Fin K)) :
    L.originalRosterGraphCCZFault marks (master.transport hL).pauli =
      R.originalRosterGraphCCZFault marks (master.transport hR).pauli := by
  let k := hL.symm.trans hR
  have h := L.originalRosterGraphCCZFault_of_selection R hSelect marks (master.transport hL).pauli
  have hPauli : mbqcOriginalRosterGeometryPauli k (master.transport hL).pauli =
      (master.transport hR).pauli :=
    congrArg (fun r : MBQCOriginalRankedGraphRecord P (Plans v d bits π' jobs tapes') S cap start => r.pauli)
      (master.transport_trans hL k)
  exact h.trans (congrArg (R.originalRosterGraphCCZFault marks) hPauli)

/-- The original Four graph faults on the master record are common to
all private rosters in the same disclosed selection. -/
theorem originalRosterGraphFourFault_onCommonChart {p : List MBQCCopyPlan} {K : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hL : p.map MBQCCopyPlan.dimensions = (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (hR : p.map MBQCCopyPlan.dimensions = (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hSelect : ∀ j, (L.originalRosterJobLeaves j).selected = (R.originalRosterJobLeaves j).selected)
    (marks : Finset (Fin K)) :
    L.originalRosterGraphFourFault marks (master.transport hL).pauli =
      R.originalRosterGraphFourFault marks (master.transport hR).pauli := by
  let k := hL.symm.trans hR
  have h := L.originalRosterGraphFourFault_of_selection R hSelect k marks (master.transport hL).pauli
  have hPauli : mbqcOriginalRosterGeometryPauli k (master.transport hL).pauli =
      (master.transport hR).pauli :=
    congrArg (fun r : MBQCOriginalRankedGraphRecord P (Plans v d bits π' jobs tapes') S cap start => r.pauli)
      (master.transport_trans hL k)
  exact h.trans (congrArg (R.originalRosterGraphFourFault marks) hPauli)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
