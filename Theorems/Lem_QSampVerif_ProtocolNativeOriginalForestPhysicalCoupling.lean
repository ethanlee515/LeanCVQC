import Theorems.Lem_QSampVerif_FiniteCommonEnvelope
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStarts

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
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

variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (H : Code (V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → Clear (run anchor))
variable (A : Code (V lam C) → Type) [∀ π, Fintype (A π)]

private abbrev Key := Control (run anchor) × Target lam C
private abbrev Row (π : Code (V lam C)) (i : Key anchor) (h : H π) :=
  OriginalForestCoupledPhysicalStart anchor other π i.1 i.2 (base π h)

/-- The original row selector at each private key, retaining the actual
accepted startup family and its canonical common clear label. -/
abbrev OriginalForestOptionalPhysicalStarts (label : ∀ π, Key anchor → A π → H π) :=
  ∀ π i b, Option (Row anchor other H base π i (label π i b))

variable (label : ∀ π, Key anchor → A π → H π)
variable (row : OriginalForestOptionalPhysicalStarts anchor other H base A label)
variable (budget : ∀ π, H π → ℝ) (mass : ∀ π, Key anchor → A π → ℝ)

private abbrev Refined (π : Code (V lam C)) := H π × (Key anchor → Option (A π))
private noncomputable instance (π : Code (V lam C)) : Fintype (Refined anchor H A π) := by
  classical
  letI : Fintype (Key anchor) := inferInstanceAs (Fintype (Control (run anchor) × Target lam C))
  letI : DecidableEq (Key anchor) := Classical.decEq _
  exact @instFintypeProd (H π) (Key anchor → Option (A π)) (inferInstanceAs (Fintype (H π)))
    (@Pi.instFintype (Key anchor) (fun _ => Option (A π)) _ _ (fun _ => inferInstanceAs (Fintype (Option (A π)))))

private abbrev refinedBase (π : Code (V lam C)) (x : Refined anchor H A π) := base π x.1

/-- The genuine weighted output of the optional fine graph rows,
averaged over the uniform original private keys. -/
def originalForestOptionalPhysicalRead (hDepth : 0 < D lam C) (y : Output lam C) : ℂ :=
  (Fintype.card (Target lam C) : ℂ)⁻¹ * ∑ s : Target lam C,
    (Fintype.card (Code (V lam C)) : ℂ)⁻¹ * ∑ π : Code (V lam C),
      (Fintype.card (Control (run anchor)) : ℂ)⁻¹ * ∑ a : Control (run anchor),
        ∑ b : A π, (row π (a,s) b).elim 0 (fun f => (f.factor.weight : ℂ) * f.factor.read hDepth y)

/-- A common mass envelope for each coarse startup label couples the
optional original fine graph rows over all private orders. The exact
output uses the original row weights and reads. -/
theorem originalForestOptionalPhysicalRead_couple
    (hDepth : 0 < D lam C)
    (hBudget : ∀ π h, 0 ≤ budget π h)
    (hMass : ∀ π i b, 0 ≤ mass π i b)
    (hWeight : ∀ π i b f, row π i b = some f →
      0 ≤ f.factor.weight ∧ f.factor.weight ≤ mass π i b)
    (hSum : ∀ π i h, (∑ b, if label π i b = h then mass π i b else 0) ≤ budget π h) :
    ∃ (joint : ∀ π, Refined anchor H A π → ℝ)
      (selected : OriginalForestCoupledPhysicalStarts anchor other (Refined anchor H A) (refinedBase anchor H base A)),
      (∀ π x, 0 ≤ joint π x) ∧ (∀ π, ∑ x, joint π x = ∑ h, budget π h) ∧
      originalForestOptionalPhysicalRead anchor other H base A label row hDepth =
        originalForestCoupledPhysicalRead anchor other (Refined anchor H A) (refinedBase anchor H base A) joint selected hDepth := by
  let Packed (π : Code (V lam C)) (i : Key anchor) := Σ h : H π, Row anchor other H base π i h
  let pack (π : Code (V lam C)) (i : Key anchor) (b : A π) : Option (Packed π i) :=
    (row π i b).map (Sigma.mk (label π i b))
  let fWeight (π : Code (V lam C)) (i : Key anchor) (f : Packed π i) := f.2.factor.weight
  let output (π : Code (V lam C)) (i : Key anchor) (y : Output lam C) (f : Packed π i) := f.2.factor.read hDepth y
  have hp (π : Code (V lam C)) (i : Key anchor) (b : A π) (f : Packed π i) (h : pack π i b = some f) :
      0 ≤ fWeight π i f ∧ fWeight π i f ≤ mass π i b := by
    cases hr : row π i b with
    | none => simp only [pack,hr,Option.map_none,reduceCtorEq] at h
    | some t =>
      have hf : (⟨label π i b,t⟩ : Packed π i) = f := Option.some.inj (by simpa only [pack,hr,Option.map_some] using h)
      subst f
      exact hWeight π i b t hr
  choose joint hPos hTotal hRead using fun π =>
    finiteCommonEnvelope_optional (pack π) (label π) (budget π) (mass π) (fWeight π)
      (hBudget π) (hMass π) (hp π) (hSum π)
  let selected : OriginalForestCoupledPhysicalStarts anchor other (Refined anchor H A) (refinedBase anchor H base A) :=
    fun π a s x => (x.2 (a,s)).bind fun b =>
      if h : label π (a,s) b = x.1 then
        (row π (a,s) b).map (fun f => cast (congrArg (Row anchor other H base π (a,s)) h) f)
      else none
  refine ⟨joint,selected,hPos,hTotal,?_⟩
  funext y
  unfold originalForestOptionalPhysicalRead originalForestCoupledPhysicalRead
  refine congrArg ((Fintype.card (Target lam C) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ => ?_)
  refine congrArg ((Fintype.card (Code (V lam C)) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  refine congrArg ((Fintype.card (Control (run anchor)) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  let i : Key anchor := (a,s)
  let picked (x : Refined anchor H A π) := (x.2 i).bind (fun b => if label π i b = x.1 then pack π i b else none)
  have hSelected (x : Refined anchor H A π) :
      (selected π a s x).elim 0 (fun f => f.factor.read hDepth y) = (picked x).elim 0 (output π i y) := by
    cases x with
    | mk h xs =>
      cases hx : xs i with
      | none => simp only [selected,picked,i,hx,Option.bind_none,Option.elim_none]
      | some b =>
        by_cases hb : label π i b = h
        · subst h
          cases hr : row π i b <;> simp [selected,picked,i,hx,hr,pack,output]
        · simp only [selected,picked,i,hx,Option.bind_some,Option.elim_none,if_neg hb,dif_neg hb]
  have hFine (b : A π) :
      (pack π i b).elim 0 (fun f => (fWeight π i f : ℂ) * output π i y f) =
        (row π i b).elim 0 (fun f => (f.factor.weight : ℂ) * f.factor.read hDepth y) := by
    cases hr : row π i b <;> simp only [pack,hr,fWeight,output,Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
  calc
    _ = ∑ b : A π, (pack π i b).elim 0 (fun f => (fWeight π i f : ℂ) * output π i y f) :=
      Finset.sum_congr rfl (fun b _ => (hFine b).symm)
    _ = ∑ x : Refined anchor H A π, (joint π x : ℂ) * (picked x).elim 0 (output π i y) :=
      (hRead π i (output π i y)).symm
    _ = _ := Finset.sum_congr rfl (fun x _ => congrArg ((joint π x : ℂ) * ·) (hSelected x).symm)

end

end QSampVerif.HNTest.NativeMeasurement
