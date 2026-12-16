import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourWeightedStartSum
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualPrefix
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartGeometry
import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZStartReference

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit
  protocolPrivatePermutation protocolPreparationRunTapes

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev AfterFour (lam : ℕ) (C : TargetCircuit) :=
  FourOriginalRosterWords (D lam C) (originalRosterWidth (Jobs lam C) (V lam C))
    ((fourPreparationJobIndices (Jobs lam C)).length*(fourTreeNodeOrder (D lam C)).length) ×
      ((OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → Bool) × Unit)

variable {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset context seed : Str → Str}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}

variable (F : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots)

private abbrev StartFamily :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    F.boundary.run F.boundary.layout.place orders slots F.boundary.member 0
private abbrev StartPads :=
  F.boundary.run.originalCCZForestSlots lam C 0 F.boundary.member → Pad (Positions (V lam C))

/-- The genuine physical pad family at a passing original Four row
already has the read interface required at the empty CCZ prefix. -/
def OriginalGraphFourStartFactor.actualFamily (reference : Str) (bits base sourceRounds : ℕ)
    (columns : Cols lam C) (fault : Fault lam C) (weight : ℝ)
    (G : Matrix (Qubits P.n) (AfterFour lam C) ℂ)
    (q : Path P (front.rounds (commonInput lam C)+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C))
    (h : F.matches (front := front) reference bits base sourceRounds columns fault weight G q) :
    StartFamily F := by
  have provenance := h.choose_spec.choose_spec
  have hOrder := provenance.2.2.2.2.1
  have hPad (p : StartPads F) := provenance.2.2.2.2.2.2.1 p
  have hTapes (p : StartPads F) :
      (F.pads.witness p).layout.tapes = protocolPreparationRunTapes lam C (offset (commonInput lam C)).length reference :=
    (hPad p).2.2.choose_spec.2.2.2.2.1
  exact
    { family := F.pads
      geometry := fun p => (F.geometry p).on _
      data := F.histories
      tape := fun p => (hPad p).2.1.trans (congrArg FourRosterReplay.secrets (hTapes p).symm)
      fixedTape := fun p q => congrArg FourRosterReplay.secrets ((hTapes p).trans (hTapes q).symm)
      order := fun p => (hPad p).2.1.trans hOrder.symm }

def OriginalGraphFourStartFactor.splitState : F.boundary.run.OriginalCCZForestVisibleState P where
  prior := F.boundary.prior
  member := F.boundary.member
  retired := fun _ _ => 1
  operator := F.outer

def OriginalGraphFourStartFactor.startFresh (hDepth : 0 < D lam C) :=
  targetOriginalFreshPacketPlacement F.boundary.layout F.boundary.run F.boundary.jobs F.boundary.roster hDepth F.boundary.seed

def OriginalGraphFourStartFactor.startBlank (hDepth : 0 < D lam C) : QState (Pprep lam C).n :=
  let A := F.boundary
  let placed := A.run.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let chart := A.run.originalCCZForestPlaceOn placed (A.run.originalCCZForestSlots lam C 0 A.member)
  fun z => if (ambientPacketBasis chart z).2 = (fun _ => false) then 1 else 0

theorem OriginalGraphFourStartFactor.splitState_length :
    F.splitState.prior.length = beforeCCZ.rounds (commonInput lam C) := by
  simpa only [OriginalGraphFourStartFactor.splitState,zero_mul,Nat.add_zero] using F.boundary.length

private theorem originalGraphFourStart_rootPlace (j : Fin (cczRootJobIndices F.boundary.run.jobs).length) :
    (F.boundary.run.originalCCZReplayBlock F.boundary.layout F.boundary.jobs j).place =
      (F.boundary.run.rootAt j).layout.place :=
  (F.boundary.run.originalCCZReplayBlock F.boundary.layout F.boundary.jobs j).place_eq_of_roster
    (F.boundary.run.rootAt j).layout ((F.boundary.layout.originalCCZBlock_roster
      (F.boundary.jobs.symm.trans (F.boundary.run.rootAt j).jobsEq)).trans
        (F.boundary.roster.trans (F.boundary.run.rootAt j).rosterEq.symm))

theorem OriginalGraphFourStartFactor.startFresh_disjoint (hDepth : 0 < D lam C)
    (j : Fin (cczRootJobIndices F.boundary.run.jobs).length) :
    Disjoint (Set.range (F.startFresh hDepth)) (Set.range (F.boundary.run.rootAt j).layout.place) := by
  rw [← originalGraphFourStart_rootPlace F j]
  exact targetOriginalFreshPacketPlacement_disjoint F.boundary.layout F.boundary.run F.boundary.jobs F.boundary.roster
    hDepth F.boundary.seed j

theorem OriginalGraphFourStartFactor.startBlank_supported (hDepth : 0 < D lam C)
    (j : Fin (cczRootJobIndices F.boundary.run.jobs).length) :
    SupportedAwayFrom (Set.range (F.boundary.run.rootAt j).layout.place) (F.startBlank hDepth) := by
  let A := F.boundary
  let R := A.run
  let placed := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let chart := R.originalCCZForestPlaceOn placed (R.originalCCZForestSlots lam C 0 A.member)
  have hSubset : Set.range (R.rootAt j).layout.place ⊆ Set.range chart := by
    rw [← originalGraphFourStart_rootPlace F j, R.originalCCZForestPlaceOn_range]
    rintro _ ⟨⟨packet,wire⟩,rfl⟩
    refine ⟨.inl (j,packet),?_,wire,rfl⟩
    rw [R.originalCCZForestSlots_zero]
    trivial
  intro x y h
  have hOutside : (ambientPacketBasis chart x).2 = (ambientPacketBasis chart y).2 := by
    funext w
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h w.val (fun hw => w.2 (hSubset hw))
  change (if (ambientPacketBasis chart x).2 = _ then (1 : ℂ) else 0) =
    (if (ambientPacketBasis chart y).2 = _ then (1 : ℂ) else 0)
  rw [hOutside]

theorem OriginalGraphFourStartFactor.startRetired_supported
    (j : Fin (cczRootJobIndices F.boundary.run.jobs).length) :
    (F.boundary.run.rootAt j).layout.TreeResidueSupported (F.splitState.member j)
      (F.boundary.run.originalCCZTreePrefix 0 j) (F.splitState.retired j) :=
  fun _ _ _ => rfl

theorem OriginalGraphFourStartFactor.startClock :
    beforeCCZ.rounds (commonInput lam C)+F.boundary.run.horizon = prior.rounds (commonInput lam C) := by
  let p : StartPads F := fun _ => ⟨0,0⟩
  have hHorizon : F.boundary.run.horizon = (F.pads.witness p).run.horizon := by
    unfold NativeCCZRun.horizon NativeCCZRun.nodes
    rw [(F.geometry p).jobs]
  rw [hHorizon]
  exact (F.histories p).clock

private theorem retainedFourRead_eq_actual (A : StartFamily F) (p : StartPads F)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    let W := A.family.witness p
    let st := beforeCCZ.rounds (commonInput lam C)
    ∀ ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      protocolNativeRetainedFourOutput Vfy lam C P st W.tape W.prior ρ =
        nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) st
          (prior.rounds (commonInput lam C)-st+(targetReadRounds lam C).length) W.prior ρ := by
  intro W st ρ
  let x := commonInput lam C
  have hBefore : st ≤ prior.rounds x := by
    rw [← (A.data p).clock]
    exact Nat.le_add_right _ _
  have hClock : Vfy.rounds x-st = prior.rounds x-st+(targetReadRounds lam C).length := by
    change Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length at hFinal
    rw [hFinal,Nat.add_comm (prior.rounds x),Nat.add_sub_assoc hBefore,Nat.add_comm]
  have hOutput (tr : Transcript) :
      (Vfy.output (Vfy.view x W.tape tr)).bind (fun s => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)) =
        protocolOriginalForestTargetOutput W tr := by
    unfold protocolOriginalForestTargetOutput
    cases Vfy.output (Vfy.view x W.tape tr) <;> rfl
  change nativeAcceptedOutput P W.next
    (fun tr => (Vfy.output (Vfy.view x W.tape tr)).bind (fun s => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)))
    st (Vfy.rounds x-st) W.prior ρ = _
  rw [hClock,funext hOutput]
  rfl

/-- The normalized Four start read is exactly the actual native CCZ
read on the same physical pad family at the empty prefix. -/
theorem OriginalGraphFourStartFactor.read_eq_actualOn
    (hDepth : 0 < D lam C) (A : StartFamily F) (hFamily : A.family = F.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    F.read hDepth = originalForestActualReadOn (place := F.boundary.layout.place) (orders := orders) (slots := slots)
      0 F.boundary.member (some A) F.outer F.clear (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) := by
  let R := F.boundary.run
  let K := StartPads F
  let ψ (p : K) := R.originalCCZForestPureKet (A.family.witness p).layout A.family.originalJobs 0 F.boundary.member
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots F.clear (occupiedPadValue p) orders
    (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth)
  let read (p : K) := protocolNativeRetainedFourOutput Vfy lam C P (beforeCCZ.rounds (commonInput lam C))
    (A.family.witness p).tape (A.family.witness p).prior (amplitudeDensity (F.outer *ᵥ ψ p))
  let read' (p : K) := nativeAcceptedOutputLinear P (A.family.witness p).next
    (protocolOriginalForestTargetOutput (A.family.witness p)) (beforeCCZ.rounds (commonInput lam C))
    (prior.rounds (commonInput lam C)-beforeCCZ.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (A.family.witness p).prior (amplitudeDensity (F.outer *ᵥ ψ p))
  have hRead (p : K) : read p = read' p := retainedFourRead_eq_actual F A p hFinal _
  have hLeft : F.read hDepth = (Fintype.card K : ℂ)⁻¹ • ∑ p : K, read p := by
    unfold OriginalGraphFourStartFactor.read read ψ OriginalGraphFourStartFactor.startFresh OriginalGraphFourStartFactor.startBlank
    rw [hFamily]
    dsimp only
    simp only [← Nat.card_eq_fintype_card]
    apply congrArg (fun v : Qubits (compiledTargetCircuit lam C).outW.length → ℂ => (Nat.card K : ℂ)⁻¹ • v)
    exact Finset.sum_congr (by ext; simp) (fun p _ => rfl)
  calc
    _ = (Fintype.card K : ℂ)⁻¹ • ∑ p : K, read p := hLeft
    _ = _ := by
      change (Fintype.card K : ℂ)⁻¹ • (∑ p : K, read p) =
        ((@Fintype.card K (Fintype.ofFinite K) : ℕ) : ℂ)⁻¹ •
          ∑ p ∈ @Finset.univ K (Fintype.ofFinite K), read' p
      simp only [← Nat.card_eq_fintype_card]
      refine congrArg (fun v : Qubits (compiledTargetCircuit lam C).outW.length → ℂ =>
        (Nat.card K : ℂ)⁻¹ • v) (Finset.sum_congr (by ext; simp) (fun p _ => hRead p))

/-- At ledger zero, the named visible and hidden forest reader consumes
the normalized physical start read for that original row. -/
theorem OriginalGraphFourStartFactor.read_eq_actualRead
    (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
    (hDepth : 0 < D lam C) (A : StartFamily F) (hFamily : A.family = F.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (H : Type) (base : H → (Fin (cczRootJobIndices F.boundary.run.jobs).length → MagicSource (D lam C) →
      RegisterBasis (V lam C) 3 → ℂ))
    (fallback : RegisterBasis (V lam C) 3 → ℂ) (h : H) (hBase : base h = F.clear) :
    F.read hDepth = originalForestActualRead (place := F.boundary.layout.place) (orders := orders) (slots := slots)
      spec F.marked F.splitState (some A) (F.startFresh hDepth) (F.startBlank hDepth) H base fallback 0 () h := by
  rw [F.read_eq_actualOn hDepth A hFamily hFinal]
  change _ = originalForestActualReadOn 0 F.boundary.member (some A) F.outer (base h)
    (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth)
  rw [hBase]

/-- The actual read at ledger zero accepts the common public split
state and its transcript for the subsequent steps. -/
theorem OriginalGraphFourStartFactor.read_eq_actualRead_atStart
    (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
    (hDepth : 0 < D lam C) (A : StartFamily F) (hFamily : A.family = F.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (state : F.boundary.run.OriginalCCZForestVisibleState P)
    (initial : Option (OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      F.boundary.run F.boundary.layout.place orders slots state.member 0))
    (hMember : F.boundary.member = state.member) (hInitial : HEq (some A) initial)
    (hOuter : state.operator = F.outer) (hRetired : state.retired = fun _ _ => 1)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type)
    (base : H → Fin (cczRootJobIndices F.boundary.run.jobs).length → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ)
    (fallback : RegisterBasis (V lam C) 3 → ℂ) (h : H)
    (hFresh : fresh = F.startFresh hDepth) (hBlank : blank = F.startBlank hDepth) (hBase : base h = F.clear) :
    F.read hDepth = originalForestActualRead (place := F.boundary.layout.place) (orders := orders) (slots := slots)
      spec F.marked state initial fresh blank H base fallback 0 () h := by
  calc
    _ = originalForestActualReadOn (place := F.boundary.layout.place) (orders := orders) (slots := slots)
        0 F.boundary.member (some A) F.outer F.clear (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) :=
      F.read_eq_actualOn hDepth A hFamily hFinal
    _ = _ := by
      change _ = originalForestActualReadOn 0 state.member initial state.operator (base h) fresh state.retired blank
      rw [hOuter,hRetired,hBase,hFresh,hBlank]
      let Actual (member : Fin (cczRootJobIndices F.boundary.run.jobs).length → CCZPublicMembers (D lam C)) :=
        OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
          (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
          F.boundary.run F.boundary.layout.place orders slots member 0
      have hTransport (member) (hm : F.boundary.member = member) (B : Option (Actual member)) (hB : HEq (some A) B) :
          originalForestActualReadOn 0 F.boundary.member (some A) F.outer F.clear
            (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) =
          originalForestActualReadOn 0 member B F.outer F.clear (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) := by
        subst member
        rw [eq_of_heq hB]
      exact hTransport state.member hMember initial hInitial

/-- The fresh wire embedding and blank outside ket are fixed by the
common zero-boundary physical chart. -/
theorem OriginalGraphFourStartFactor.startCharts_eq
    (G : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots)
    (hDepth : 0 < D lam C) (hPlace : F.boundary.layout.place = G.boundary.layout.place)
    (hGeometry : F.boundary.run.SuffixGeometryOn G.boundary.run 0) :
    F.startFresh hDepth = G.startFresh hDepth ∧ F.startBlank hDepth = G.startBlank hDepth :=
  ⟨F.boundary.startFreshPlacement_eq G.boundary hDepth hPlace hGeometry,
    F.boundary.startBlank_eq G.boundary hDepth hPlace slots⟩

/-- A common accepted placement fixes both initial columns across
all of the original code and order tapes. -/
theorem OriginalGraphFourStartFactor.startCharts_eq_of_place
    {otherOrders : TargetCCZIndex lam C → Fin 3 → Bool}
    (G : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset otherOrders slots)
    (hDepth : 0 < D lam C) (hPlace : F.boundary.layout.place = G.boundary.layout.place) :
    F.startFresh hDepth = G.startFresh hDepth ∧ F.startBlank hDepth = G.startBlank hDepth := by
  let A := F.boundary
  let B := G.boundary
  have hNodes : A.run.nodes = B.run.nodes := by
    unfold NativeCCZRun.nodes
    rw [A.jobs,B.jobs]
  have hState : A.seed = B.seed := A.initialSeed.trans
    ((congrArg (NativeCCZKeyState.initial (Pprep lam C).n) hNodes).trans B.initialSeed.symm)
  have hChart := A.layout.selectedPhysicalInput_eq_of_place B.layout A.run B.run A.jobs B.jobs hDepth A.seed B.seed
    hPlace A.roster B.roster (fun _ => congrArg (cczStateMembers _ ∘ NativeCCZKeyState.verifierState) hState)
  refine ⟨?_,A.startBlank_eq B hDepth hPlace slots⟩
  apply Function.Embedding.ext
  intro z
  exact congrArg (fun chart : TargetSelectedPhysicalInput (V lam C) lam C (Pprep lam C).n => chart.originalFreshWire z) hChart

/-- The all-live reference of the same actual zero-boundary placement. -/
def OriginalGraphFourStartFactor.startReference (hDepth : 0 < D lam C) :
    Matrix (Qubits (Pprep lam C).n) (Qubits (Pprep lam C).n) ℂ :=
  let A := F.boundary
  let R := A.run
  let placed := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let S := R.originalCCZForestSlots lam C 0 A.member
  let chart := R.originalCCZForestPlaceOn placed S
  let roles := @Fintype.card S (R.originalCCZForestSlotsFintype S)
  let blank (z : AmbientPacketReference chart) : ℂ := if z = (fun _ => false) then 1 else 0
  (liveReference (RegisterBasis (V lam C) roles) (amplitudeDensity blank)).submatrix
    (ambientPacketBasis chart) (ambientPacketBasis chart)

/-- The actual initial forest reference is the decorated Four anchor's
reference on its original ambient wire chart. -/
theorem OriginalGraphFourStartFactor.startReference_eq_anchor
    {bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^V lam C))} {tapes keys : List Str}
    (H : FourRosterReplay (V lam C) (D lam C) bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (Jobs lam C) tapes keys)
    (hDepth : 0 < D lam C) (hPlace : F.boundary.layout.place = H.originalWirePlacement) :
    let L := H.originalRosterAfterFourCCZPlacement
    F.startReference hDepth = L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords (V lam C) (D lam C) (Jobs lam C)) * Lᴴ := by
  intro L
  let A := F.boundary
  let R := A.run
  let placed := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let chart := R.originalCCZForestPlaceOn placed (R.originalCCZForestSlots lam C 0 A.member)
  have hChart : Set.range chart = forestSelectedWires H.originalWirePlacement isPreparedLeaf := by
    have hRange := R.targetOriginalCCZForestStart_range A.jobs A.member A.layout A.roster hDepth A.seed slots
    change Set.range chart = forestSelectedWires A.layout.place isPreparedLeaf at hRange
    exact hRange.trans (congrArg (fun p => forestSelectedWires p isPreparedLeaf) hPlace)
  exact (H.originalRosterAfterFourCCZPlacement_frontierReference chart hChart).symm

end

end QSampVerif.HNTest.NativeMeasurement
