import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedActorTransport
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedPair

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

private abbrev Ref (P : Prover) (r m : ℕ) := Qubits (r*r-m) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))

/-- The literal private provider's coherent spectator agrees with the
common raw source column on its exact physical placement. -/
theorem nativeSourcePristineGraphRawCell_originalBook_canonicalProvider {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f)
    (majority actualMajority : Bool) (hMajority : actualMajority = majority) (u : cell.OriginalGraphUnused) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    let index := nativeSourcePristineGraphRawCell_originalBook_unusedEquiv P p hN hm hK hSize modes hModes cipher reference T f cell
    let place := Equiv.cast (congrArg (Ref P p.side) hm)
    let history := actual.originalGraphHistory modes rfl
    let tags := actual.2.2.2.2.2.2.2.2
    let orientation := if actualMajority then history.graphBankOrientation actual.marked true else history.orientation actual.marked
    let labels := nativeSourceGraphSpectatorLabelCompletion (hm ▸ hSize) (history.graphLabels actual.marked tags)
      (actual.originalGraphUnusedWord modes (index u))
    let ψ := nativeSourceGraphSpectatorKet (hm ▸ hSize) actual.marked orientation labels (zeroState P.n)
    (if actualMajority then star ψ else ψ) = cell.originalGraphSpectator modes hModes majority u ∘ place.symm := by
  subst actualMajority
  intro actual index place history tags orientation labels ψ
  have hActual := actual.originalGraphSpectator_eq_provider modes rfl majority (index u)
  refine hActual.trans (funext fun v => ?_)
  have hShared := nativeSourcePristineGraphRawCell_originalBook_spectator_apply P p hN hm hK hSize modes hModes
    cipher reference T f cell majority u (place.symm v)
  change actual.originalGraphSpectator modes rfl majority (index u) (place (place.symm v)) =
      cell.originalGraphSpectator modes hModes majority u (place.symm v) at hShared
  exact (congrArg (actual.originalGraphSpectator modes rfl majority (index u)) (place.apply_symm_apply v)).symm.trans hShared

/-- The exact orientation correction on the private source book uses
the same original minority sites as its common mode chart. -/
theorem nativeSourcePristineGraphRawCell_originalBook_canonicalMinority {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f)
    (majority actualMajority : Bool) (hMajority : actualMajority = majority) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    let privateHistory := actual.originalGraphHistory modes rfl
    let commonHistory := cell.originalGraphHistory modes hModes
    let privateOrientation := if actualMajority then privateHistory.graphBankOrientation actual.marked true
      else privateHistory.orientation actual.marked
    let commonOrientation := if majority then commonHistory.graphBankOrientation cell.marked true
      else commonHistory.orientation cell.marked
    nativeSourceMinoritySites p.side actual.marked privateOrientation =
      nativeSourceMinoritySites p.side cell.marked commonOrientation := by
  subst actualMajority
  subst N'
  subst m'
  cases hModes
  rfl

end QSampVerif.HNTest.NativeMeasurement
