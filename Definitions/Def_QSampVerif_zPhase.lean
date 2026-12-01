import Mathlib

set_option autoImplicit false

namespace QSampVerif

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7), (391)
p.142 and §13.9 p.178: the phase set `Z = {1, i, −1, −i}`, enumerated as `z_k = i^k`,
`k = 0, 1, 2, 3`. -/
noncomputable def zPhase (k : Fin 4) : ℂ := Complex.I ^ (k : ℕ)

end QSampVerif
