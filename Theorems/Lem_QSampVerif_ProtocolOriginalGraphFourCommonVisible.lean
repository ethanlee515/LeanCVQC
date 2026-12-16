import Theorems.Lem_QSampVerif_ProtocolOriginalGraphFourVisibleRows
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualStartAdapter

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ FourRosterReplay
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs NativeFixedTranscript.Path

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev FourJobs (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (Jobs lam C)).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := originalRosterWidth (Jobs lam C) (V lam C)
private abbrev Rows (lam : ℕ) (C : TargetCircuit) :=
  Σ a : PreparationRosterLeaf (D lam C) (Jobs lam C), Fin ((Jobs lam C)[a.1].resourceRows (V lam C))
private abbrev Columns (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev FourFault (lam : ℕ) (C : TargetCircuit) := FourJobs lam C → Fin (4^D lam C) → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Observe (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  (Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
    (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)
private abbrev reference (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) :=
  protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length
private abbrev order (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (t : Str) (i : TargetCCZIndex lam C) :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
    (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length t)
private abbrev sourceRounds (b : ℕ) (family : ℕ → TargetCircuit → PublicSource) (suffix offset : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (t : Str) :=
  let x := commonInput lam C
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length t)
  2*rspAttemptCount p.calibration p.modes.length p.defect+1

private theorem absent_of_no_value {A : Type*} (a : Option A) (h : ∀ x, a ≠ some x) : a = none := by
  cases a with
  | none => rfl
  | some x => exact (h x rfl).elim

/-- The original ranked Four replies carry a common outer ciphertext and live
reference. The reference masses of the visible rows exhaust the selected graph
ciphertext's mass whenever a genuine startup row supplies the public chart. -/
theorem originalGraphFourVisible_commonReference
    {S : QFHEScheme} {b : ℕ} {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {I : Type*} (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (slots : Slots lam C)
    (hDepth : 0 < D lam C) (roster : I → OriginalRankedGraphCoins lam C)
    (background : ∀ i k, (originalRankedGraphCodeOrderFiber lam C (roster i)).1 =
      (originalRankedGraphCodeOrderFiber lam C (roster k)).1)
    (observe : I → Observe lam C P) (columns : I → Columns lam C) (fault : I → Fault lam C)
    (fourFault : FourFault lam C) (η : I → Unit → ℂ) (G : Matrix (Qubits P.n) (Rows lam C → Bool) ℂ) :
    let x := commonInput lam C
    let tape := reference lam C offset ∘ roster
    let Row := OriginalGraphFourVisibleRow front lam C P
    let Factor (i : I) := OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset (order lam C offset (tape i)) slots
    ∀ (starts : ∀ i, Row → Option (Factor i)),
      (∀ i j F, starts i j = some F →
        OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase)
          (family := family) lam C P bank retained offset (tape i) slots (protocolCoinPrecision (protocolScale lam C.encode.length))
          (physicalBase x).length (sourceRounds b family suffix offset lam C (tape i)) (observe i) (columns i) (fault i) fourFault (η i)
          (G.submatrix id (Prod.fst : ((Rows lam C → Bool) × Unit) → (Rows lam C → Bool))) j F) →
      (∀ i j, starts i j = none) ∨
        ∃ (place : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
          (outer : Row → Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
          (Ω : Matrix (Qubits (Pprep lam C).n) (Qubits (Pprep lam C).n) ℂ),
          Ω.PosSemidef ∧ (∀ i j F, starts i j = some F →
            F.boundary.layout.place = place ∧ F.outer = outer j ∧ F.startReference hDepth = Ω) ∧
          ∑ j : Row, refMass Ω (outer j) = graphEffectiveCipherMass G := by
  intro x tape Row Factor starts hLive
  by_cases hAny : ∃ i j F, starts i j = some F
  · let i₀ := hAny.choose
    let j₀ := hAny.choose_spec.choose
    let F₀ := hAny.choose_spec.choose_spec.choose
    have live₀ : starts i₀ j₀ = some F₀ := hAny.choose_spec.choose_spec.choose_spec
    let G' := G.submatrix id (Prod.fst : ((Rows lam C → Bool) × Unit) → (Rows lam C → Bool))
    have published (i : I) (j : Row) (F : Factor i) (live : starts i j = some F) :=
      originalGraphFourVisibleWitness_publish lam C P bank retained offset (tape i) slots (observe i)
        (columns i) (fault i) fourFault (η i) G' j F (hLive i j F live)
    choose css scale clear past keys decoKeys read decorate hData using published
    let seed := read i₀ j₀ F₀ live₀
    let start := front.rounds x
    let cap := Vfy.msgBound x
    let deco := start+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let disclose := (protocolPreparationReveal lam C (offset x).length (tape i₀)).take cap
    let Gvis (j : Row) := seed.originalGraphFourVisibleOuter seed P start (beforeCCZ.msgBound x) cap deco count
      (past i₀ j₀ F₀ live₀) disclose (css i₀ j₀ F₀ live₀) (scale i₀ j₀ F₀ live₀) (clear i₀ j₀ F₀ live₀)
      G j.1 j.2.1 j.2.2.1 j.2.2.2
    let L := seed.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords (V lam C) (D lam C) (Jobs lam C)) * Lᴴ
    have hΩ : Ω.PosSemidef := (nativePacketUniformReference_posSemidef _).mul_mul_conjTranspose_same L
    refine Or.inr ⟨seed.originalWirePlacement,Gvis,Ω,hΩ,?_,?_⟩
    · intro i j F live
      let R := read i j F live
      let H := decorate i j F live
      have hPlace := originalGraphFourRankedReplay_place_eq lam C offset physicalBase (roster i) (roster i₀)
        (background i i₀) H seed
      have hStart : F.boundary.layout.place = H.originalWirePlacement := (hData i j F live).2.2.1
      have hRounds := originalGraphFourSourceRounds_eq b family suffix offset lam C (tape i₀) (tape i)
      have hLength := (hData i₀ j₀ F₀ live₀).1.trans (hData i j F live).1.symm
      have hBad (k : FourJobs lam C) : (clear i₀ j₀ F₀ live₀ k).bad = (clear i j F live k).bad := by
        funext t
        exact ((hData i₀ j₀ F₀ live₀).2.1 k t).trans ((hData i j F live).2.1 k t).symm
      have hOuter := originalGraphFourRankedReplay_visibleOuter_eq lam C offset physicalBase (roster i₀) (roster i)
        (background i₀ i) hRounds seed R H P start (beforeCCZ.msgBound x) cap deco count
        (past i₀ j₀ F₀ live₀) (past i j F live) hLength (css i₀ j₀ F₀ live₀) (css i j F live)
        (scale i₀ j₀ F₀ live₀) (scale i j F live) (clear i₀ j₀ F₀ live₀) (clear i j F live) hBad G
        j.1 j.2.1 j.2.2.1 j.2.2.2
      have hG : G'.submatrix id (fun a : Rows lam C → Bool => (a,())) = G := rfl
      have hActual := (hData i j F live).2.2.2
      have hActual' := hActual.trans (congrArg (fun X =>
        R.originalGraphFourVisibleOuter H P start (beforeCCZ.msgBound x) cap deco count (past i j F live)
          ((protocolPreparationReveal lam C (offset x).length (tape i)).take cap) (css i j F live) (scale i j F live)
          (clear i j F live) X j.1 j.2.1 j.2.2.1 j.2.2.2) hG)
      have hReference := F.startReference_eq_anchor H hDepth hStart
      have hPlaced := H.originalRosterAfterFourCCZPlacement_eq_of_wirePlacement seed hPlace
      exact ⟨hStart.trans hPlace,hActual'.trans hOuter.symm,
        hReference.trans (congrArg (fun T => T * nativePacketUniformReference _ * Tᴴ) hPlaced)⟩
    · have hMass := originalGraphFourVisibleOuter_reference seed P start (beforeCCZ.msgBound x) cap deco count
        (past i₀ j₀ F₀ live₀) disclose (css i₀ j₀ F₀ live₀) (scale i₀ j₀ F₀ live₀) (clear i₀ j₀ F₀ live₀) G
      simpa only [Row,OriginalGraphFourVisibleRow,Fintype.sum_prod_type,Gvis] using hMass
  · exact Or.inl (fun i j => absent_of_no_value (starts i j) (fun F h => hAny ⟨i,j,F,h⟩))

end

end QSampVerif.HNTest.NativeMeasurement
