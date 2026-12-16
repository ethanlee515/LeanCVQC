import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourUniform

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

/-- Read the visible disclosure and raw Four reply before averaging
the private CCZ and retained Four root pads. The same Four outer
operator and nonnegative coefficient can then be used in every pad
row of that average. -/
theorem originalGraphFourUniform_averageOrder
    {C D Raw Q Root Op Y : Type*} [Fintype C] [Fintype D] [Fintype Raw] [Fintype Q] [Fintype Root]
    [AddCommMonoid Y] [Module ℂ Y] (anchor : C)
    (outer : C → D → Raw → Q → Op) (weight : C → D → Raw → Q → ℝ)
    (read : C → D → Raw → Root → Op → Y)
    (hCommon : ∀ c k a r q, outer c a r q = outer k a r q ∧ weight c a r q = weight k a r q) :
    (Fintype.card C : ℂ)⁻¹ • ∑ c, ∑ a, ∑ r, (Fintype.card Root : ℂ)⁻¹ •
      ∑ root, ∑ q, (weight c a r q : ℂ) • read c a r root (outer c a r q) =
    ∑ a, ∑ r, ∑ q, (weight anchor a r q : ℂ) • ((Fintype.card C : ℂ)⁻¹ •
      ∑ c, (Fintype.card Root : ℂ)⁻¹ • ∑ root, read c a r root (outer anchor a r q)) := by
  let scalar := (Fintype.card C : ℂ)⁻¹
  let rootScalar := (Fintype.card Root : ℂ)⁻¹
  let term (c : C) (a : D) (r : Raw) (q : Q) (root : Root) :=
    scalar • rootScalar • (weight anchor a r q : ℂ) • read c a r root (outer anchor a r q)
  calc
    _ = ∑ c, ∑ a, ∑ r, ∑ root, ∑ q, term c a r q root := by
      simp only [term,scalar,rootScalar,Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun root _ =>
        Finset.sum_congr rfl fun q _ => ?_
      rw [(hCommon c anchor a r q).1,(hCommon c anchor a r q).2]
    _ = ∑ c, ∑ a, ∑ r, ∑ q, ∑ root, term c a r q root :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ r, ∑ q, ∑ root, term c a r q root := Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ c, ∑ q, ∑ root, term c a r q root :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ r, ∑ q, ∑ c, ∑ root, term c a r q root :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [term,scalar,rootScalar,Finset.smul_sum,smul_comm (weight anchor _ _ _ : ℂ)]

end QSampVerif.HNTest.NativeMeasurement
