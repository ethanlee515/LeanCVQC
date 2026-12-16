import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestNodeAverage
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestLiteralFields
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodePauliReadout

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 15100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C

/-- The actual selected original forest read expands into its literal
native raw paths and Pauli cells, with the exact next-pad means. -/
theorem protocolNativeOriginalForest_pauliAverage
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} (P : Prover)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (R : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n) (member : Roots R → CCZPublicMembers (D lam C))
    (j : Roots R) (node : CCZTreeNode (D lam C))
    (place : PreparedRosterAddress (V lam C) (D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (V lam C) (D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place) :
    let x := commonInput lam C
    let v := V lam C
    let d := D lam C
    let ambient := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := start+k*Rounds
    let next := start+(k+1)*Rounds
    let remain := prior.rounds x-next+(targetReadRounds lam C).length
    let S := R.originalCCZForestSlots lam C k member → Pad (Positions v)
    let chosen (m : Pick) := currentMember R member j node m
    let T (m : Pick) := R.originalCCZForestSlots lam C (k+1) (chosen m) → Pad (Positions v)
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x start g r split tracks lam C),
    let A (m : Pick) := selectedFamily R member j node L m
    let z (m : Pick) : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W (m : Pick) (a : Path P clock Rounds) := onNode R (chosen m) j node (A m) (z m) a
    let E (m : Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    L.HasGeometry →
    (∀ p : S, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
    (∀ n, (cczUseReadWord n).length*(3*7^v) ≤ r) → 36*(3*7^v) ≤ r → 2*(3*7^v) ≤ r →
    (∀ p : S, (L.witness p).run.orders = secrets (L.witness p).layout.tapes) →
    (∀ p q : S, secrets (L.witness p).layout.tapes = secrets (L.witness q).layout.tapes) →
    ∀ (cells : ∀ (a : Path P clock Rounds) (m : Pick),
        OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
          R member j node L place orders slots a m)
      (clear : Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
      (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
      (retired : Roots R → QState ambient) (blank : QState ambient),
    (∀ i : Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place)) →
    (∀ i : Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix k i) (retired i)) →
    (∀ i : Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
    ∀ G : Matrix (Qubits P.n) (Qubits ambient) ℂ,
      let cipher (p : S) := G *ᵥ R.originalCCZForestPureKet (L.witness p).layout L.originalJobs k
        member g r slots clear (occupiedPadValue p) orders fresh retired blank
      let child (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (a i)
      let _ : Fintype S := Fintype.ofFinite _
      let _ (m : Pick) : Fintype (T m) := Fintype.ofFinite _
      (Fintype.card S : ℂ)⁻¹ • ∑ p : S,
        nativeAcceptedOutputLinear P (L.witness p).next (protocolOriginalForestTargetOutput (L.witness p))
          clock (Rounds+remain) (L.witness p).prior (amplitudeDensity (cipher p)) =
      ∑ a : Path P clock Rounds, ∑ m : Pick,
        let F := (W m a).publicFields
        let cap := Vfy.msgBound x
        let U := ∀ i : Fin (14*10), nativeUseLayerGroupWidth v i ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw i)).take cap).length
        let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
        let B := ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take cap).length
        if (U ∧ S) ∧ B then
          ∑ q : Mask v, ∑ s : Syn v × Syn v, ∑ d : OriginalDecoderPauliTape v,
            (Fintype.card (T m) : ℂ)⁻¹ • ∑ p : T m,
              Q.originalNodePauliReadout node (chosen m j) split tracks R.π cap F q s d G (E m p).1 child
                (pureNodeOutside R (chosen m) j node (A m) (z m) slots clear orders fresh retired blank (E m p).2)
                ((cells a m).read p) (W m a).selected
        else 0 := by
  intro x v d ambient start g r k clock next remain S chosen T L A z W E hGeom hData hUse hSyn hBell hTape hOrder
    cells clear fresh retired blank hFresh hRet hBlank G cipher child inst₀ inst₁
  refine (protocolNativeOriginalForest_nodeAverage P hPrior R member j node place orders slots Q hChart L hGeom hData
    hUse hSyn hBell hTape hOrder cells clear fresh retired blank hFresh hRet hBlank G).trans ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro m _
  let out (p : T m) :=
    pureNodeOutside R (chosen m) j node (A m) (z m) slots clear orders fresh retired blank (E m p).2
  exact Q.originalNodeSelectedPauliReadout_eq node (chosen m j) split tracks R.π (Vfy.msgBound x) (W m a).publicFields
    G (fun p : T m => (E m p).1) child out (cells a m).read (W m a).selected

end

end QSampVerif.HNTest.NativeMeasurement
