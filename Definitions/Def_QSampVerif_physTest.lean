import Definitions.Def_QSampVerif_zPhase
import Definitions.Def_QAlgorithms_Defs_Channel

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7), (391),
p.142 (PDF 143): the physical tests `A_z = (A + zB)/2`, `C_w = (C + wD)/2` and
`p_{b,z,w} = Tr[M C_w Φ_b(A_z ξ A_z†) C_w†]`, for `z, w ∈ Z`. -/
noncomputable def physTest {ι₀ ι₁ ι₂ ι₃ : Type*} [Fintype ι₃]
    (M : Matrix ι₃ ι₃ ℂ) (C D : Matrix ι₃ ι₂ ℂ) (Φ : Superop ι₁ ι₂) (A B : Matrix ι₁ ι₀ ℂ)
    (ξ : Matrix ι₀ ι₀ ℂ) [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] (z w : ℂ) : ℂ :=
  Matrix.trace (M * ((2⁻¹ : ℂ) • (C + w • D)) *
    Φ (((2⁻¹ : ℂ) • (A + z • B)) * ξ * ((2⁻¹ : ℂ) • (A + z • B))ᴴ) *
    ((2⁻¹ : ℂ) • (C + w • D))ᴴ)

end QSampVerif
