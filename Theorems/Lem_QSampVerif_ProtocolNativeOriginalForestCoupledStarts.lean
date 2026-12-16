import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualStartRebase
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonTelescope

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (V lam C) ≤ protocolFourReportSlots lam C
private abbrev Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Fin 14 → Fin 3 → Bool
private abbrev Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : Slots lam C}

private abbrev Factor (orders : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots

variable (anchor : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset)
  (slots := slots) orders)

private abbrev run := anchor.boundary.run
private abbrev placed := anchor.boundary.layout
private abbrev jobs := anchor.boundary.jobs
private abbrev length := anchor.rosterLength.symm
private abbrev state := anchor.splitState

variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : Roots (run anchor) → Fin (14^D lam C) → Bool)
variable (fallback : RegisterBasis (V lam C) 3 → ℂ)
variable (H : Code (V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear (run anchor)) (weight : ∀ π, H π → ℝ)
variable (π : Code (V lam C)) (a : Control (run anchor)) (s : Target lam C)

private abbrev keyRun := originalForestCoupledRun (run anchor) (jobs anchor) (length anchor) other π a s
private abbrev keyState := originalForestCoupledInitial (run anchor) (jobs anchor) (length anchor) other (state anchor) π a s
private abbrev keyFamily := OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  (keyRun anchor other π a s) (placed anchor).place (fun i g => s (i,g)) slots (keyState anchor other π a s).member 0

/-- A live selected original Four start, with its actual private tape
and normalized clear input attached to the common visible geometry. -/
structure OriginalForestCoupledPhysicalStart (clear : Clear (run anchor)) where
  factor : Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset)
    (slots := slots) (fun i g => s (i,g))
  actual : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    factor.boundary.run factor.boundary.layout.place (fun i g => s (i,g)) slots factor.boundary.member 0
  genuine : actual.family = factor.pads
  place_eq : (placed anchor).place = factor.boundary.layout.place
  outer_eq : factor.outer = anchor.outer
  code_eq : factor.boundary.run.π = π
  orders_eq : factor.boundary.run.orders = originalForestCommonOrderWord (run anchor) (jobs anchor) s other a
  clear_eq : clear = factor.clear ∘ (run anchor).originalCCZRootIndexEquiv factor.boundary.run
    ((jobs anchor).trans factor.boundary.jobs.symm)

variable {anchor other π a s}
variable {clear : Clear (run anchor)}
variable (row : OriginalForestCoupledPhysicalStart anchor other π a s clear)

private theorem OriginalForestCoupledPhysicalStart.geometry :
    (keyRun anchor other π a s).SuffixGeometryEq row.factor.boundary.run :=
  NativeCCZRun.SuffixGeometryEq.of_fullOrder ((jobs anchor).trans row.factor.boundary.jobs.symm)
    row.code_eq.symm row.orders_eq.symm
    ((placed anchor).originalCCZRootPlaces_eq row.factor.boundary.layout (run anchor) row.factor.boundary.run
      (jobs anchor) row.factor.boundary.jobs anchor.boundary.roster row.factor.boundary.roster row.place_eq)

/-- Place the genuine zero-pad family on the common public run while
retaining its witness, tape, and target order for every pad. -/
def OriginalForestCoupledPhysicalStart.family : keyFamily anchor other π a s := by
  let R := keyRun anchor other π a s
  let T := row.factor.boundary.run
  let member := (keyState anchor other π a s).member
  let hJobs : R.jobs = T.jobs := (jobs anchor).trans row.factor.boundary.jobs.symm
  let E := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T hJobs member row.factor.boundary.member
  let family := row.actual.family.atStartOn hJobs member
  have hPlace (p) : (row.actual.family.witness p).layout.place = (placed anchor).place :=
    (row.actual.data p).place_eq.trans row.place_eq.symm
  have hPerm (p) : R.π = (row.actual.family.witness p).run.π := by
    have h := (row.factor.geometry p).perm
    rw [← row.genuine] at h
    exact row.code_eq.symm.trans h
  have hOrders (p) : (row.actual.family.witness p).run.orders = R.orders :=
    (row.actual.order p).trans row.orders_eq
  have hGeo (p) : R.SuffixGeometryEq (row.actual.family.witness p).run := by
    let W := row.actual.family.witness p
    exact NativeCCZRun.SuffixGeometryEq.of_fullOrder ((jobs anchor).trans W.jobs.symm) (hPerm p) (hOrders p).symm
      ((placed anchor).originalCCZRootPlaces_eq W.layout (run anchor) W.run (jobs anchor) W.jobs
        anchor.boundary.roster W.roster (hPlace p).symm)
  exact ⟨family,fun p => (hGeo (p ∘ E.symm)).on _,fun p => row.place_eq.symm ▸ row.actual.data (p ∘ E.symm),
    fun p => row.actual.tape (p ∘ E.symm),fun p q => row.actual.fixedTape (p ∘ E.symm) (q ∘ E.symm),
    fun p => hOrders (p ∘ E.symm)⟩

/-- The common startup read agrees pointwise with the normalized actual
Four suffix of the selected live row. -/
theorem OriginalForestCoupledPhysicalStart.read_eq
    (hDepth : 0 < D lam C)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    originalForestActualReadOn 0 (keyState anchor other π a s).member (some row.family) anchor.outer clear
      (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) = row.factor.read hDepth := by
  let R := keyRun anchor other π a s
  let T := row.factor.boundary.run
  let e := (run anchor).originalCCZRootIndexEquiv T ((jobs anchor).trans row.factor.boundary.jobs.symm)
  have hClear : clear ∘ e.symm = row.factor.clear :=
    (congrArg (fun f : Clear (run anchor) => f ∘ e.symm) row.clear_eq).trans
      (funext fun j => congrArg row.factor.clear (e.apply_symm_apply j))
  have hCharts := anchor.startCharts_eq_of_place row.factor hDepth row.place_eq
  have hMap : row.family.family = row.actual.family.atStartOn
      (row.family.family.originalJobs.trans row.actual.family.originalJobs.symm) (keyState anchor other π a s).member := rfl
  have hRead := originalForestActualReadOn_startRebase R T (placed anchor).place row.factor.boundary.layout.place
    (fun i g => s (i,g)) slots (keyState anchor other π a s).member row.factor.boundary.member row.family row.actual
    hMap (row.geometry.on 0) anchor.outer clear (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth)
  change _ = originalForestActualReadOn 0 row.factor.boundary.member (some row.actual)
    anchor.outer (clear ∘ e.symm) (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) at hRead
  have hOut :
      originalForestActualReadOn 0 row.factor.boundary.member (some row.actual)
        anchor.outer (clear ∘ e.symm) (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) =
      originalForestActualReadOn 0 row.factor.boundary.member (some row.actual)
        row.factor.outer row.factor.clear (row.factor.startFresh hDepth) (fun _ _ => 1) (row.factor.startBlank hDepth) := by
    rw [hClear,hCharts.1,hCharts.2,row.outer_eq]
  exact hRead.trans (hOut.trans (row.factor.read_eq_actualOn hDepth row.actual row.genuine hFinal).symm)

variable (anchor other π a s)

/-- At each original private key and common label either the actual
Four row is selected or the physical contribution is zero. -/
abbrev OriginalForestCoupledPhysicalStarts :=
  ∀ π : Code (V lam C), ∀ a : Control (run anchor), ∀ s : Target lam C, ∀ h : H π,
    Option (OriginalForestCoupledPhysicalStart anchor other π a s (base π h))

variable (rowAt : OriginalForestCoupledPhysicalStarts anchor other H base)

/-- Carry the optional genuine physical pad families into the common
chronological forest fold. -/
def originalForestCoupledPhysicalFamilies :
    OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      (run anchor) (jobs anchor) (length anchor) other (placed anchor).place slots (state anchor) H :=
  fun π a s h => (rowAt π a s h).map OriginalForestCoupledPhysicalStart.family

/-- The actual optional Four reader on the common row labels. -/
def originalForestCoupledPhysicalRead (hDepth : 0 < D lam C) (o : Output lam C) : ℂ :=
  (Fintype.card (Target lam C) : ℂ)⁻¹ * ∑ s : Target lam C,
    (Fintype.card (Code (V lam C)) : ℂ)⁻¹ * ∑ π : Code (V lam C),
      (Fintype.card (Control (run anchor)) : ℂ)⁻¹ * ∑ a : Control (run anchor),
        ∑ h : H π, (weight π h : ℂ) * (rowAt π a s h).elim 0 (fun row => row.factor.read hDepth o)

omit [∀ π : Code (V lam C), Fintype (H π)] in
theorem originalForestCoupledPhysicalFamilies_read
    (hDepth : 0 < D lam C)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (h : H π) :
    originalForestActualRead (R := keyRun anchor other π a s) (place := (placed anchor).place)
      (orders := fun i g => s (i,g)) (slots := slots) spec leaf (keyState anchor other π a s)
      (originalForestCoupledPhysicalFamilies anchor other H base rowAt π a s h)
      (anchor.startFresh hDepth) (anchor.startBlank hDepth) (H π) (base π) fallback 0 () h =
        (rowAt π a s h).elim 0 (fun row => row.factor.read hDepth) := by
  change originalForestActualReadOn 0 (keyState anchor other π a s).member ((rowAt π a s h).map OriginalForestCoupledPhysicalStart.family)
    anchor.outer (base π h) (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) = _
  cases rowAt π a s h with
  | none => rfl
  | some row => exact row.read_eq hDepth hFinal

/-- The joint key mean of the real chronological reader is exactly
the weighted average of the optional actual graph Four starts. -/
theorem originalForestCoupledPhysicalRead_eq
    (hDepth : 0 < D lam C)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    originalForestCoupledRead (run anchor) (jobs anchor) (length anchor) other (placed anchor).place slots spec leaf (state anchor)
      (anchor.startFresh hDepth) (anchor.startBlank hDepth) fallback H base weight
      (originalForestCoupledPhysicalFamilies anchor other H base rowAt) =
        originalForestCoupledPhysicalRead anchor other H base weight rowAt hDepth := by
  funext o
  unfold originalForestCoupledRead originalForestCoupledMean originalForestCoupledKeyRead originalForestCoupledPhysicalRead
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum]
  apply congrArg (fun x : ℂ => (Fintype.card (Target lam C) : ℂ)⁻¹ * x)
  refine Finset.sum_congr rfl fun s _ => congrArg (fun x : ℂ => (Fintype.card (Code (V lam C)) : ℂ)⁻¹ * x) ?_
  refine Finset.sum_congr rfl fun π _ => congrArg (fun x : ℂ => (Fintype.card (Control (run anchor)) : ℂ)⁻¹ * x) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => congrArg (fun x : ℂ => (weight π h : ℂ) * x) ?_
  have hRead := congrArg (fun read : Output lam C → ℂ => read o)
    (originalForestCoupledPhysicalFamilies_read anchor other spec leaf fallback H base π a s rowAt hDepth hFinal h)
  have hEval : ((rowAt π a s h).elim 0 (fun row => row.factor.read hDepth)) o =
      (rowAt π a s h).elim 0 (fun row => row.factor.read hDepth o) := by
    cases rowAt π a s h <;> rfl
  rw [← hEval,← hRead]
  exact (originalForestActualReadOn_positive (R := keyRun anchor other π a s) (place := (placed anchor).place)
    (orders := fun i g => s (i,g)) (slots := slots) 0 (keyState anchor other π a s).member
    (originalForestCoupledPhysicalFamilies anchor other H base rowAt π a s h) anchor.outer (base π h)
    (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) o).2.symm

/-- The chosen original fresh coordinates extend the actual initial
layout to the common forest chart. -/
abbrev OriginalGraphFourStartFactor.startForestChart (hDepth : 0 < D lam C) :=
  (run anchor).targetOriginalCCZForestPlace (placed anchor) (jobs anchor) anchor.boundary.roster hDepth anchor.boundary.seed

/-- The prepared initial exterior is constant on all live coordinates
of the actual common forest. -/
theorem OriginalGraphFourStartFactor.startBlank_supportedOn (hDepth : 0 < D lam C) :
    SupportedAwayFrom (Set.range ((run anchor).originalCCZForestPlaceOn (anchor.startForestChart hDepth)
      ((run anchor).originalCCZForestSlots lam C 0 (state anchor).member))) (anchor.startBlank hDepth) := by
  let chart := (run anchor).originalCCZForestPlaceOn (anchor.startForestChart hDepth)
    ((run anchor).originalCCZForestSlots lam C 0 (state anchor).member)
  intro x y h
  have hOutside : (ambientPacketBasis chart x).2 = (ambientPacketBasis chart y).2 := by
    funext w
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h w.val w.2
  change (if (ambientPacketBasis chart x).2 = _ then (1 : ℂ) else 0) =
    (if (ambientPacketBasis chart y).2 = _ then (1 : ℂ) else 0)
  rw [hOutside]

/-- There are no retired factors at the initial visible cut. Its
budget is the actual decorated Four reference charge. -/
theorem OriginalGraphFourStartFactor.startVisibleBudget_eq (hDepth : 0 < D lam C) :
    (run anchor).originalCCZForestVisibleBudget P (anchor.startForestChart hDepth) 0
      (state anchor) (anchor.startBlank hDepth) = refMass (anchor.startReference hDepth) anchor.outer := by
  let chart := (run anchor).originalCCZForestPlaceOn (anchor.startForestChart hDepth)
    ((run anchor).originalCCZForestSlots lam C 0 (state anchor).member)
  have hExterior : (run anchor).originalCCZForestExterior chart (state anchor).retired (anchor.startBlank hDepth) =
      (fun z : AmbientPacketReference chart => if z = (fun _ => false) then 1 else 0) := by
    funext z
    simp only [originalCCZForestExterior, OriginalGraphFourStartFactor.splitState, Finset.prod_const_one, one_mul]
    change (if (ambientPacketBasis chart ((ambientPacketBasis chart).symm (0,z))).2 = _ then (1 : ℂ) else 0) = _
    rw [Equiv.apply_symm_apply]
    rfl
  unfold originalCCZForestVisibleBudget
  change refMass ((run anchor).originalCCZForestReference chart (state anchor).retired (anchor.startBlank hDepth))
    anchor.outer = _
  unfold originalCCZForestReference
  rw [hExterior]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
