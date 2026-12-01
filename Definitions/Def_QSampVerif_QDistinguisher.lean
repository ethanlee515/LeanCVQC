import Definitions.Def_QSampVerif_tup

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Theorem 14.2, p.185 (PDF 186): "every efficient quantum distinguisher D"; §3.11, p.23:
"polynomial-size quantum circuits with nonuniform classical advice".

A quantum distinguisher: `n` wires started in `|0…0⟩`; the classical input `z` is written into
the wires `inW` by `X` flips (as `padEnc (encOpt z)`, so `⊥` and every string are told apart);
a layered Clifford+T circuit runs; the wire `outWire` is measured and `1` means "real". -/
structure QDistinguisher where
  /-- Number of wires. -/
  n : ℕ
  /-- Wires receiving the classical input. -/
  inW : List (Fin n)
  /-- The circuit. -/
  circ : Layered n
  /-- The measured output wire. -/
  outWire : Fin n

namespace QDistinguisher

/-- The size of a distinguisher: wires, input wires, instructions and the output wire. -/
def size (D : QDistinguisher) : ℕ := D.n + D.inW.length + numInstr D.circ + 1

/-- A distinguisher is well formed: distinct input wires, disjoint gates in each layer. -/
def Valid (D : QDistinguisher) : Prop := D.inW.Nodup ∧ ∀ l ∈ D.circ, LayerOk l

/-- `Pr[D(z) = 1]`: the Born probability that the output wire reads `1`. -/
noncomputable def accept (D : QDistinguisher) (z : Option Str) : ℝ :=
  ∑ y : Qubits D.n,
    if y D.outWire then
      ‖runLayered D.circ (loadX D.inW (padEnc (encOpt z)) (zeroState D.n)) y‖ ^ 2 else 0

end QDistinguisher

/-- The distinguishing advantage (484), p.185:
`|Pr_{z∼μ}[D(z) = 1] − Pr_{z∼ν}[D(z) = 1]|`. -/
noncomputable def advantage (D : QDistinguisher) (μ ν : Option Str → ℝ) : ℝ :=
  |∑' z : Option Str, μ z * D.accept z - ∑' z : Option Str, ν z * D.accept z|

end QSampVerif
