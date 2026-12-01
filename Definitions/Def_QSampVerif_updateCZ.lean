import Definitions.Def_QAlgorithms_Defs_Gates

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Definition 4.1, (43), p.25 (PDF 26):
`updateCZ(x₁, t₁, x₂, t₂) = (x₁, t₁ + 4x₂, x₂, t₂ + 4x₁)`. "All X-exponents are interpreted
modulo 2, and all T-exponents modulo 8" (p.25), so `x ∈ ZMod 2` and `t ∈ ZMod 8`. -/
def updateCZ (x₁ : ZMod 2) (t₁ : ZMod 8) (x₂ : ZMod 2) (t₂ : ZMod 8) :
    ZMod 2 × ZMod 8 × ZMod 2 × ZMod 8 :=
  (x₁, t₁ + 4 * ((x₂.val : ℕ) : ZMod 8), x₂, t₂ + 4 * ((x₁.val : ℕ) : ZMod 8))

/-- The one-time pad `X^x T^t` on one qubit (p.25), with the published `pauliX` and `gateT`;
the exponents are the representatives `x.val ∈ {0, 1}` and `t.val ∈ {0, …, 7}`. -/
noncomputable def padXT (x : ZMod 2) (t : ZMod 8) : Matrix Bool Bool ℂ :=
  pauliX ^ x.val * gateT ^ t.val

end QSampVerif
