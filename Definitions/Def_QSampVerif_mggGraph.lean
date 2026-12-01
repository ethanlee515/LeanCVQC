import Definitions.Def_QSampVerif_Multigraph

set_option autoImplicit false

namespace QSampVerif

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Definition 3.14 (Margulis–Gabber–Galil graph), (39), p.21 (PDF 22): the multigraph `G_{r_G}` on
`Z²_{r_G}` with neighbour maps `(x ± 2y, y)`, `(x ± (2y+1), y)`, `(x, y ± 2x)`, `(x, y ± (2x+1))`,
arithmetic modulo `r_G ≥ 1` (`NeZero r`); "Each map and its inverse specify opposite endpoints of the same edges;
parallel edges and loops are retained."

**Formalization Note.** Each `−` map is the inverse of the corresponding `+` map, so the edge
multiset has one edge `s(v, f(v))` for every vertex `v` and every forward map
`f ∈ {(x + 2y, y), (x + 2y + 1, y), (x, y + 2x), (x, y + 2x + 1)}`; the `−` maps give the same edges
from the other endpoint. Every vertex has degree 8 (a loop counts twice). -/
def mggGraph (r : ℕ) [NeZero r] : Multigraph (ZMod r × ZMod r) where
  edges := (Finset.univ : Finset (ZMod r × ZMod r)).val.bind fun v =>
    {s(v, (v.1 + 2 * v.2, v.2)), s(v, (v.1 + (2 * v.2 + 1), v.2)),
      s(v, (v.1, v.2 + 2 * v.1)), s(v, (v.1, v.2 + (2 * v.1 + 1)))}

end QSampVerif
