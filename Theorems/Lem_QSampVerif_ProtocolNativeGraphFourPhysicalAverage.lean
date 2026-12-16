import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPhysicalStartRow
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartAverage
import Theorems.Lem_QSampVerif_ProtocolNativeRetainedFourReadout

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Graph (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2
private abbrev RootPads (lam : ℕ) (C : TargetCircuit) := TargetOriginalFourRootPads (V lam C) lam C
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ
private abbrev Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (lam : ℕ) (C : TargetCircuit) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks

variable {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit}

private abbrev Pads (A : Boundary Vfy beforeCCZ Pprep split tracks lam C) :=
  A.run.originalCCZForestSlots lam C 0 A.member → Pad (Positions (V lam C))
private abbrev Family (A : Boundary Vfy beforeCCZ Pprep split tracks lam C) :=
  OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy (commonInput lam C) (beforeCCZ.rounds (commonInput lam C))
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev Replay (ambient lam : ℕ) (C : TargetCircuit) (bits base sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^V lam C))) (tapes keys : List Str) :=
  FourRosterReplay (V lam C) (D lam C) bits base ambient sourceRounds
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (Jobs lam C) tapes keys

private theorem weightedDecorationAverage {Q U W : Type*} [Fintype Q] [Fintype U] [Fintype W]
    {K : Q → Type*} [∀ q, Fintype (K q)] (E : ∀ q, K q ≃ U × W)
    (kept : U → W → ℂ) (read : Q → U → W → ℂ) (normalized : ∀ q, K q → ℂ) (weight : Q → ℂ)
    (hRead : ∀ u w, kept u w = ∑ q, read q u w)
    (hNormalize : ∀ q p, read q (E q p).1 (E q p).2 = weight q * normalized q p) :
    (Fintype.card U : ℂ)⁻¹ * ∑ u, (Fintype.card W : ℂ)⁻¹ * ∑ w, kept u w =
      ∑ q : Q, weight q * ((Fintype.card (K q) : ℂ)⁻¹ * ∑ p, normalized q p) := by
  let a := (Fintype.card U : ℂ)⁻¹
  let b := (Fintype.card W : ℂ)⁻¹
  calc
    _ = a * ∑ u, ∑ q, b * ∑ w, read q u w := by
      apply congrArg (a * ·)
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [hRead]
      rw [Finset.sum_comm,Finset.mul_sum]
    _ = ∑ q, a * ∑ u, b * ∑ w, read q u w := by
      simp only [Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun q _ => ?_
      let f (p : U × W) := read q p.1 p.2
      have hAvg : (Fintype.card (K q) : ℂ)⁻¹ * (∑ p, f (E q p)) = a * ∑ u, b * ∑ w, read q u w := by
        rw [(E q).sum_comp f,Fintype.card_congr (E q),Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type]
        unfold a b
        rw [← Finset.mul_sum,← mul_assoc,mul_comm (Fintype.card W : ℂ)⁻¹]
      refine hAvg.symm.trans ?_
      simp_rw [f,hNormalize,← Finset.mul_sum]
      rw [mul_left_comm]

/-- The exact original post-Four output, with the private graph and
Four root keys replaced by the original uniform physical CCZ pad word
at each genuine decoration reply. -/
def ProtocolNativeGraphFourPhysicalAverageSpec
    (prior : ClassicalVerifier) (bank retained offset : Str → Str)
    {bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^V lam C))} {tapes : List Str}
    {Q : Type*} [Fintype Q] (P : Prover)
    (A : Q → Boundary Vfy beforeCCZ Pprep split tracks lam C) (L : ∀ q, Family (A q))
    (hDepth : 0 < D lam C) (slots : Slots lam C)
    (columns : Cols lam C) (fault : Fault lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (G : Q → Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
    (kept : Graph lam C → RootPads lam C → Output lam C) (read : Q → Graph lam C → RootPads lam C → Output lam C) : Prop :=
  let start := beforeCCZ.rounds (commonInput lam C)
  let placed (q : Q) := (A q).run.targetOriginalCCZForestPlace (A q).layout (A q).jobs (A q).roster hDepth (A q).seed
  let chart (q : Q) := (A q).run.originalCCZForestPlaceOn (placed q) ((A q).run.originalCCZForestSlots lam C 0 (A q).member)
  let blank (q : Q) (x : Qubits (Pprep lam C).n) : ℂ := if (ambientPacketBasis (chart q) x).2 = (fun _ => false) then 1 else 0
  let fresh (q : Q) := targetOriginalFreshPacketPlacement (A q).layout (A q).run (A q).jobs (A q).roster hDepth (A q).seed
  let marked (q : Q) (j : Fin (cczRootJobIndices (A q).run.jobs).length) :=
    fault ((A q).run.originalCCZForestStartJobIndex (A q).jobs j)
  let leaf (q : Q) := (A q).run.originalCCZForestStartGraphLeaf (A q).jobs columns (marked q)
  let clear (q : Q) (j : Fin (cczRootJobIndices (A q).run.jobs).length) :=
    Sum.elim (leaf q j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
  let weight (q : Q) := (A q).run.originalCCZForestStartGraphWeight (A q).jobs columns
  let normalized (q : Q) (p : Pads (A q)) :=
    let W := (L q).witness p
    let ψ := (A q).run.originalCCZForestPureKet W.layout (A q).jobs 0 (A q).member
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots (clear q)
      (occupiedPadValue p) order (fresh q) (fun _ _ => 1) (blank q)
    protocolNativeRetainedFourOutput Vfy lam C P start W.tape W.prior (amplitudeDensity (G q *ᵥ ψ))
  (∀ c root, kept c root = ∑ q, read q c root) →
  (∀ i l, fault i l = false →
    let a := originalCCZRosterJobIndex (Jobs lam C) i
    ∃ c : ℂ, columns a (originalCCZRosterLeafIndex (D lam C) i l) = c •
      (Jobs lam C)[a].plainResourceColumn (V lam C) ((secrets tapes).getD a.val false) π) →
  (∀ q (p : Pads (A q)),
    let word := originalGraphFourStartPadWord (A q).run (A q).jobs (A q).member p
    let W := (L q).witness p
    ∃ (keys : List Str) (F : Replay (Pprep lam C).n lam C bits base sourceRounds π tapes keys),
      (A q).run.SuffixGeometryEq W.run ∧
      ProtocolOriginalForestTargetData prior bank retained offset (A q).layout.place order slots W ((L q).fresh p) ∧
      W.layout.MatchesFourData bits base sourceRounds π tapes keys ∧
      read q word.1 word.2 = protocolNativeRetainedFourOutput Vfy lam C P start W.tape W.prior
        (amplitudeDensity (G q *ᵥ F.originalRosterAfterFourCCZDecoratedCipher
          (originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns)))) →
  (∀ q, (A q).run.OriginalCCZForestClearInvariant (marked q) 0 (clear q) ∧ 0 ≤ weight q) ∧
  (Fintype.card (Graph lam C) : ℂ)⁻¹ • ∑ c : Graph lam C, (Fintype.card (RootPads lam C) : ℂ)⁻¹ • ∑ root, kept c root =
    ∑ q : Q, (weight q : ℂ) • ((Fintype.card (Pads (A q)) : ℂ)⁻¹ • ∑ p, normalized q p)

/-- The exact original admitted decoration read enters the CCZ forest
on its normalized plaintext product and unrestricted initial pads. -/
theorem protocolNativeGraphFour_physicalAverage
    {prior : ClassicalVerifier} {bank retained offset context seed : Str → Str}
    {bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^V lam C))} {tapes : List Str}
    {Q : Type*} [Fintype Q] (P : Prover)
    (A : Q → Boundary Vfy beforeCCZ Pprep split tracks lam C) (L : ∀ q, Family (A q))
    (hSeed : TargetInitialFromViewSpec context seed) (hDepth : 0 < D lam C) (slots : Slots lam C)
    (columns : Cols lam C) (fault : Fault lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (G : Q → Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
    (kept : Graph lam C → RootPads lam C → Output lam C) (read : Q → Graph lam C → RootPads lam C → Output lam C) :
    ProtocolNativeGraphFourPhysicalAverageSpec prior bank retained offset (bits := bits) (base := base) (sourceRounds := sourceRounds)
      (π := π) (tapes := tapes) P A L hDepth slots columns fault order G kept read := by
  delta ProtocolNativeGraphFourPhysicalAverageSpec
  intro start placed chart blank fresh marked leaf clear weight normalized hKept hClean hRows
  let word (q : Q) (p : Pads (A q)) := originalGraphFourStartPadWord (A q).run (A q).jobs (A q).member p
  have hCell (q : Q) (p : Pads (A q)) :
      ((A q).run.OriginalCCZForestClearInvariant (marked q) 0 (clear q) ∧ 0 ≤ weight q) ∧
      read q (word q p).1 (word q p).2 = (weight q : ℂ) • normalized q p := by
    obtain ⟨keys,F,hGeometry,hData,hRecord,hRead⟩ := hRows q p
    have hSecret (a : Fin (Jobs lam C).length) : (secrets tapes).getD a.val false = F.originalJobSecret a := by
      have hRows : (secrets tapes).length = (Jobs lam C).length :=
        (List.length_map (fun w : Str => w.getD 0 false)).trans F.rows.symm
      exact List.getD_eq_getElem _ _ (hRows.symm ▸ a.isLt)
    have hCleanF (j : Fin (cczRootJobIndices (A q).run.jobs).length) (l : Fin (14^D lam C))
        (h : marked q j l = false) :
        let i := (A q).run.originalCCZForestStartJobIndex (A q).jobs j
        let a := originalCCZRosterJobIndex (Jobs lam C) i
        ∃ c : ℂ, columns a (originalCCZRosterLeafIndex (D lam C) i l) = c •
          (Jobs lam C)[a].plainResourceColumn (V lam C) (F.originalJobSecret a) π := by
      intro i a
      rw [← hSecret]
      exact hClean i l h
    obtain ⟨hInv,hWeight,hDyad⟩ := protocolNativeGraphFour_physicalStartRow (A q) (L q) p F hSeed hDepth
      slots columns (marked q) order hGeometry hData hRecord hCleanF
    let W := (L q).witness p
    let effect := protocolNativeRetainedFourOutput Vfy lam C P start W.tape W.prior
    have hEval := congrArg effect (hDyad P.n (G q))
    refine ⟨⟨hInv,hWeight⟩,hRead.trans ?_⟩
    exact hEval.trans (map_smul effect (weight q : ℂ) _)
  refine ⟨fun q => (hCell q (fun _ => ⟨0,0⟩)).1,?_⟩
  funext z
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  let E (q : Q) := originalGraphFourStartPadEquiv (A q).run (A q).jobs (A q).member
  refine weightedDecorationAverage (K := fun q => Pads (A q)) E (fun c root => kept c root z)
    (fun q c root => read q c root z) (fun q p => normalized q p z) (fun q => (weight q : ℂ)) ?_ ?_
  · intro c root
    rw [hKept,Finset.sum_apply]
  · intro q p
    have h := congrArg (fun f : Output lam C => f z) (hCell q p).2
    simp only [Pi.smul_apply,smul_eq_mul] at h
    exact h

end

end QSampVerif.HNTest.NativeMeasurement
