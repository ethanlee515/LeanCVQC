import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualStartAdapter
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureTransport
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZSharedGeometry

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TrapCode Distillation CCZInjection OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- The original physical packet name composes along the public job
ledger even when the authenticated private rows change. -/
theorem originalCCZForestSlotTransport_trans
    {v d ambient lam : ℕ} {C : TargetCircuit} (R T U : NativeCCZRun v d ambient)
    (hRT : R.jobs = T.jobs) (hTU : T.jobs = U.jobs) (a : R.OriginalCCZForestSlot lam C) :
    T.originalCCZForestSlotTransport U hTU (R.originalCCZForestSlotTransport T hRT a) =
      R.originalCCZForestSlotTransport U (hRT.trans hTU) a := by
  cases a with
  | inl a => rfl
  | inr a => rfl

/-- At ledger zero every physical packet is occupied. The particular
future public members therefore have no effect on this pad chart. -/
def originalCCZForestStartOccupiedEquiv
    {v d ambient lam : ℕ} {C : TargetCircuit} (R T : NativeCCZRun v d ambient)
    (hJobs : R.jobs = T.jobs) (membersR : Roots R → CCZPublicMembers d) (membersT : Roots T → CCZPublicMembers d) :
    R.originalCCZForestSlots lam C 0 membersR ≃ T.originalCCZForestSlots lam C 0 membersT :=
  (R.originalCCZForestSlotTransport T hJobs).subtypeEquiv fun a => by
    rw [R.originalCCZForestSlots_zero,T.originalCCZForestSlots_zero]
    rfl

/-- Specializing the actual forest transport to zero leaves the
unopened member choices free while preserving the physical pure ket. -/
theorem originalCCZForestPureKet_transport_start
    {v d ambient lam : ℕ} {C : TargetCircuit} (R T : NativeCCZRun v d ambient)
    (B : TargetAcceptedLayout v d ambient lam C)
    (hR : R.jobs = protocolPreparationJobs lam C) (hT : T.jobs = protocolPreparationJobs lam C)
    (geometry : R.SuffixGeometryOn T 0)
    (membersR : Roots R → CCZPublicMembers d) (membersT : Roots T → CCZPublicMembers d) (gates reports : ℕ)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
    (pad : R.originalCCZForestSlots lam C 0 membersR → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (retired : Roots R → QState ambient) (blank : QState ambient) :
    let e := R.originalCCZRootIndexEquiv T (hR.trans hT.symm)
    let occupied := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T (hR.trans hT.symm) membersR membersT
    R.originalCCZForestPureKet B hR 0 membersR gates reports slots clear (occupiedPadValue pad) order fresh retired blank =
      T.originalCCZForestPureKet B hT 0 membersT gates reports slots
        (clear ∘ e.symm) (occupiedPadValue (pad ∘ occupied.symm)) order fresh (retired ∘ e.symm) blank := by
  intro e occupied
  let slot := R.originalCCZForestSlotTransport (lam := lam) (C := C) T (hR.trans hT.symm)
  have hPad : occupiedPadValue (pad ∘ occupied.symm) = occupiedPadValue pad ∘ slot.symm := by
    funext a
    let b : T.originalCCZForestSlots lam C 0 membersT := ⟨a,by rw [T.originalCCZForestSlots_zero]; trivial⟩
    have hb := occupiedPadValue_at (pad ∘ occupied.symm) b
    have ha := occupiedPadValue_at pad (occupied.symm b)
    exact hb.trans ha.symm
  have hGeometry : R.SuffixGeometryOn T (0*cczDistillationNodeRounds) := by simpa only [zero_mul] using geometry
  refine (R.originalCCZForestPureKet_transport T B hR hT hGeometry membersR gates reports slots clear
    (occupiedPadValue pad) order fresh retired blank).trans ?_
  rw [← hPad]
  exact T.originalCCZForestPureKet_startMembers B hT (membersR ∘ e.symm) membersT gates reports slots
    (clear ∘ e.symm) (occupiedPadValue (pad ∘ occupied.symm)) order fresh (retired ∘ e.symm) blank

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TrapCode Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- Reindex the same authentic zero-pad witnesses on a common original
packet ledger. Future member choices do not change the occupied word. -/
def atStartOn {v d ambient lam : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {R T : NativeCCZRun v d ambient} {membersT : Roots T → CCZPublicMembers d}
    (L : OriginalCCZPhysicalBoundaryFamily T membersT 0 Vfy x start gates reports split tracks lam C)
    (hJobs : R.jobs = T.jobs) (membersR : Roots R → CCZPublicMembers d) :
    OriginalCCZPhysicalBoundaryFamily R membersR 0 Vfy x start gates reports split tracks lam C := by
  let e := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T hJobs membersR membersT
  refine ⟨hJobs.trans L.originalJobs,fun p => L.witness (p ∘ e.symm),fun p => L.fresh (p ∘ e.symm),
    fun _ _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩
  intro p a
  let W := L.witness (p ∘ e.symm)
  have h := L.pad (p ∘ e.symm) (e a)
  change W.physicalPad (L.fresh (p ∘ e.symm))
    (T.originalCCZForestSlotTransport W.run (L.originalJobs.trans W.jobs.symm)
      (R.originalCCZForestSlotTransport T hJobs a.val)) = p (e.symm (e a)) at h
  rw [R.originalCCZForestSlotTransport_trans T W.run, e.symm_apply_apply] at h
  exact h

theorem atStartOn_witness {v d ambient lam : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {R T : NativeCCZRun v d ambient} {membersT : Roots T → CCZPublicMembers d}
    (L : OriginalCCZPhysicalBoundaryFamily T membersT 0 Vfy x start gates reports split tracks lam C)
    (hJobs : R.jobs = T.jobs) (membersR : Roots R → CCZPublicMembers d)
    (p : R.originalCCZForestSlots lam C 0 membersR → Pad (Positions v)) :
    (L.atStartOn hJobs membersR).witness p =
      L.witness (p ∘ (R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T hJobs membersR membersT).symm) := rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Layout (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) :=
  TargetAcceptedLayout (V lam C) (D lam C) ambient lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str}
variable {orders ordersG : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}

private abbrev Factor := OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots

variable (F : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (lam := lam) (C := C) (P := P) (bank := bank) (retained := retained)
  (offset := offset) (orders := orders) (slots := slots))
variable (G : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (lam := lam) (C := C) (P := P) (bank := bank) (retained := retained)
  (offset := offset) (orders := ordersG) (slots := slots))

/-- The original selected bank has one entry per public job, even
when those entries retain different authenticated key bytes. -/
theorem OriginalGraphFourStartFactor.rosterLength :
    F.boundary.run.roster.length = (Jobs lam C).length := by
  rw [← F.boundary.roster]
  simp only [TargetAcceptedLayout.roster,preparationSelectedRosterBank,List.length_map,List.length_range]

def OriginalGraphFourStartFactor.commonStartRun : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n :=
  F.boundary.run.withSecrets G.boundary.run.π G.boundary.run.orders
    (G.boundary.run.orderLength.trans (G.rosterLength.trans F.rosterLength.symm))

theorem OriginalGraphFourStartFactor.commonStartGeometry (hPlace : F.boundary.layout.place = G.boundary.layout.place) :
    (F.commonStartRun G).SuffixGeometryEq G.boundary.run :=
  NativeCCZRun.SuffixGeometryEq.of_fullOrder (F.boundary.jobs.trans G.boundary.jobs.symm) rfl rfl
    (F.boundary.layout.originalCCZRootPlaces_eq G.boundary.layout F.boundary.run G.boundary.run
      F.boundary.jobs G.boundary.jobs F.boundary.roster G.boundary.roster hPlace)

/-- Every actual zero-pad witness of the cell retains its private code
and order on the common public root chart. -/
def OriginalGraphFourStartFactor.commonStartFamily
    (hPlace : F.boundary.layout.place = G.boundary.layout.place)
    (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      G.boundary.run G.boundary.layout.place ordersG slots G.boundary.member 0)
    (hFamily : A.family = G.pads) :
    OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      (F.commonStartRun G) F.boundary.layout.place ordersG slots F.boundary.member 0 := by
  let R := F.commonStartRun G
  let T := G.boundary.run
  let hJobs : R.jobs = T.jobs := F.boundary.jobs.trans G.boundary.jobs.symm
  let E := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T hJobs F.boundary.member G.boundary.member
  let family := A.family.atStartOn hJobs F.boundary.member
  have hPlaceAt (p) : (A.family.witness p).layout.place = F.boundary.layout.place :=
    (A.data p).place_eq.trans hPlace.symm
  have hPermAt (p) : R.π = (A.family.witness p).run.π := by
    have h := (G.geometry p).perm
    rw [← hFamily] at h
    exact h
  have hGeometryAt (p) : R.SuffixGeometryEq (A.family.witness p).run := by
    let W := A.family.witness p
    exact NativeCCZRun.SuffixGeometryEq.of_fullOrder (F.boundary.jobs.trans W.jobs.symm) (hPermAt p) (A.order p).symm
      (F.boundary.layout.originalCCZRootPlaces_eq W.layout F.boundary.run W.run F.boundary.jobs W.jobs
        F.boundary.roster W.roster (hPlaceAt p).symm)
  refine ⟨family,fun p => (hGeometryAt (p ∘ E.symm)).on _,?_,fun p => A.tape (p ∘ E.symm),
    fun p q => A.fixedTape (p ∘ E.symm) (q ∘ E.symm),fun p => A.order (p ∘ E.symm)⟩
  intro p
  exact hPlace.symm ▸ A.data (p ∘ E.symm)

/-- A common-ledger zero family reads the same actual native suffix,
with the normalized input carried by the original occupied-slot
equivalence. -/
theorem originalForestActualReadOn_startRebase
    (R T : NativeCCZRun (V lam C) (D lam C) (Pprep lam C).n)
    (placeR placeT : PreparedRosterAddress (V lam C) (D lam C) (Jobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : Slots lam C)
    (membersR : Roots R → CCZPublicMembers (D lam C)) (membersT : Roots T → CCZPublicMembers (D lam C))
    (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      R placeR orders slots membersR 0)
    (B : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      T placeT orders slots membersT 0)
    (hFamily : A.family = B.family.atStartOn (A.family.originalJobs.trans B.family.originalJobs.symm) membersR)
    (geometry : R.SuffixGeometryOn T 0)
    (K : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
    (clear : Roots R → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin (Pprep lam C).n)
    (retired : Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) :
    let e := R.originalCCZRootIndexEquiv T (A.family.originalJobs.trans B.family.originalJobs.symm)
    originalForestActualReadOn 0 membersR (some A) K clear fresh retired blank =
      originalForestActualReadOn 0 membersT (some B) K (clear ∘ e.symm) fresh (retired ∘ e.symm) blank := by
  intro e
  let st := beforeCCZ.rounds (commonInput lam C)
  let left := R.originalCCZForestSlots lam C 0 membersR → Pad (Positions (V lam C))
  let right := T.originalCCZForestSlots lam C 0 membersT → Pad (Positions (V lam C))
  let occupied := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T
    (A.family.originalJobs.trans B.family.originalJobs.symm) membersR membersT
  let pads : left ≃ right := Equiv.arrowCongr occupied (Equiv.refl _)
  let : Fintype left := Fintype.ofFinite _
  let : Fintype right := Fintype.ofFinite _
  let effect (W : OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy
      (commonInput lam C) st (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks)
      (ψ : QState (Pprep lam C).n) :=
    nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) st
      (prior.rounds (commonInput lam C)-st+(targetReadRounds lam C).length) W.prior (amplitudeDensity (K *ᵥ ψ))
  let readL (p : left) :=
    effect (A.family.witness p) (R.originalCCZForestPureKet (A.family.witness p).layout A.family.originalJobs 0 membersR
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear (occupiedPadValue p) orders fresh retired blank)
  let readR (p : right) :=
    effect (B.family.witness p) (T.originalCCZForestPureKet (B.family.witness p).layout B.family.originalJobs 0 membersT
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots (clear ∘ e.symm) (occupiedPadValue p)
      orders fresh (retired ∘ e.symm) blank)
  have hRead (p : left) : readL p = readR (pads p) := by
    have hWitness : A.family.witness p = B.family.witness (pads p) := by
      rw [hFamily]
      rfl
    simp only [readL,readR,hWitness]
    exact congrArg (effect (B.family.witness (pads p)))
      (R.originalCCZForestPureKet_transport_start T (B.family.witness (pads p)).layout
        A.family.originalJobs B.family.originalJobs geometry membersR membersT
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear p orders fresh retired blank)
  change (Fintype.card left : ℂ)⁻¹ • (∑ p : left, readL p) =
    (Fintype.card right : ℂ)⁻¹ • (∑ p : right, readR p)
  rw [Fintype.card_congr pads]
  exact congrArg (fun x : Qubits (compiledTargetCircuit lam C).outW.length → ℂ =>
    (Fintype.card right : ℂ)⁻¹ • x)
    ((Finset.sum_congr rfl (fun p _ => hRead p)).trans (pads.sum_comp readR))


/-- The actual graph start read is exactly the normalized read on the
common zero ledger, using the genuine private code, order and target
order of this cell. -/
theorem OriginalGraphFourStartFactor.read_eq_commonStart
    (hPlace : F.boundary.layout.place = G.boundary.layout.place) (hDepth : 0 < D lam C)
    (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      G.boundary.run G.boundary.layout.place ordersG slots G.boundary.member 0)
    (hFamily : A.family = G.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    let R := F.commonStartRun G
    let e := R.originalCCZRootIndexEquiv G.boundary.run (F.boundary.jobs.trans G.boundary.jobs.symm)
    G.read hDepth =
      originalForestActualReadOn (R := R) (place := F.boundary.layout.place) (orders := ordersG) (slots := slots)
        0 F.boundary.member (some (F.commonStartFamily G hPlace A hFamily))
        G.outer (G.clear ∘ e) (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) := by
  intro R e
  let B := F.commonStartFamily G hPlace A hFamily
  have hMap : B.family = A.family.atStartOn (B.family.originalJobs.trans A.family.originalJobs.symm) F.boundary.member := rfl
  have hCharts := F.startCharts_eq_of_place G hDepth hPlace
  have hClear : (G.clear ∘ e) ∘ e.symm = G.clear :=
    funext fun j => congrArg G.clear (e.apply_symm_apply j)
  have hRebase := originalForestActualReadOn_startRebase R G.boundary.run F.boundary.layout.place G.boundary.layout.place
    ordersG slots F.boundary.member G.boundary.member B A hMap ((F.commonStartGeometry G hPlace).on 0)
    G.outer (G.clear ∘ e) (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth)
  dsimp only at hRebase
  rw [hClear] at hRebase
  have hChartRead := congrArg₂ (fun fresh blank =>
    originalForestActualReadOn (R := G.boundary.run) (place := G.boundary.layout.place) (orders := ordersG)
      (slots := slots) 0 G.boundary.member (some A) G.outer G.clear fresh (fun _ _ => 1) blank)
    hCharts.1.symm hCharts.2.symm
  exact (G.read_eq_actualOn hDepth A hFamily hFinal).trans (hChartRead.trans hRebase.symm)

/-- At the original empty ledger, the common public transcript can
carry the same initial operator and member into the later fold. -/
theorem OriginalGraphFourStartFactor.read_eq_commonStartRead
    {context seed : Str → Str}
    (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
    (hPlace : F.boundary.layout.place = G.boundary.layout.place) (hDepth : 0 < D lam C)
    (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      G.boundary.run G.boundary.layout.place ordersG slots G.boundary.member 0)
    (hFamily : A.family = G.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (initial : Transcript)
    (leaf : Roots (F.commonStartRun G) → Fin (14^D lam C) → Bool)
    (H : Type) (base : H → Roots (F.commonStartRun G) → MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ)
    (fallback : RegisterBasis (V lam C) 3 → ℂ) (h : H) :
    let R := F.commonStartRun G
    let e := R.originalCCZRootIndexEquiv G.boundary.run (F.boundary.jobs.trans G.boundary.jobs.symm)
    let state : R.OriginalCCZForestVisibleState P := ⟨initial,F.boundary.member,fun _ _ => 1,G.outer⟩
    base h = G.clear ∘ e →
    G.read hDepth =
      originalForestActualRead (R := R) (place := F.boundary.layout.place) (orders := ordersG) (slots := slots)
        spec leaf state (some (F.commonStartFamily G hPlace A hFamily))
        (F.startFresh hDepth) (F.startBlank hDepth) H base fallback 0 () h := by
  intro R e state hBase
  rw [F.read_eq_commonStart G hPlace hDepth A hFamily hFinal]
  change _ = originalForestActualReadOn (R := R) 0 F.boundary.member (some (F.commonStartFamily G hPlace A hFamily))
    G.outer (base h) (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth)
  rw [hBase]

end

end QSampVerif.HNTest.NativeMeasurement
