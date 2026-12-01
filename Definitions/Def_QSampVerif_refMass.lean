import Mathlib

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7), p.175
and p.178 (PDF 176, 179): the reference mass `µ(A) = Tr(A Ω A†)` of an operator `A` with respect
to the reference operator `Ω`.

**Formalization Note.** `µ(A)` is the real part of the trace; for positive semidefinite `Ω` the
trace is real and nonnegative, so nothing is lost. -/
noncomputable def refMass {ι κ : Type*} [Fintype ι] [Fintype κ] (Ω : Matrix ι ι ℂ)
    (A : Matrix κ ι ℂ) : ℝ :=
  (Matrix.trace (A * Ω * Aᴴ)).re

end QSampVerif
