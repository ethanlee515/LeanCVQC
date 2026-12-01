import Definitions.Def_QSampVerif_TargetCircuit

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- One round of a quantum prover acting on its persistent core of `n` qubits: the incoming
message is written into the wires `inW` by `X` flips, the layered Clifford+T circuit `circ` is
applied, and the wires `outW` are measured in the computational basis; the outcome is the reply. -/
structure RoundStep (n : ℕ) where
  /-- Wires receiving the incoming message. -/
  inW : List (Fin n)
  /-- The circuit applied in this round. -/
  circ : Layered n
  /-- Wires measured to produce the reply. -/
  outW : List (Fin n)

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7), §3.11,
p.23 (PDF 24): "We consider polynomial-size quantum circuits with nonuniform classical advice."

A quantum prover (or adversary): a core of `n` qubits started in `|0…0⟩` and one `RoundStep` per
round. The core persists between rounds; any classical advice is hard-wired into the circuits.
In a round without a step the prover replies with the empty string and leaves its core alone.

**Formalization Note.** The prover sees only the messages (loaded as `padEnc m`, so that the
message length is visible), never the verifier's coins. Measurements are projective in the
computational basis. No quantum advice is allowed (paper.md decision 6). -/
structure Prover where
  /-- Number of qubits of the core. -/
  n : ℕ
  /-- The round steps, in order. -/
  steps : List (RoundStep n)

namespace Prover

/-- The size of a prover: core qubits plus, for every round, the input wires, the instructions
and the measured wires. -/
def size (P : Prover) : ℕ :=
  P.n + (P.steps.map fun s => s.inW.length + numInstr s.circ + s.outW.length).sum

/-- A prover is well formed: distinct wires in each wire list, disjoint gates in each layer. -/
def Valid (P : Prover) : Prop :=
  ∀ s ∈ P.steps, s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ, LayerOk l

/-- The classical description of a prover. -/
def encode (P : Prover) : Str :=
  tup [unary P.n,
    tup (P.steps.map fun s => tup [wireList s.inW, encCirc s.circ, wireList s.outW])]

end Prover

/-- Theorem 14.5, p.189: "a QPT prover". A family of provers, one for each security parameter
`λ` and target circuit `C`, is quantum polynomial time when every member is well formed and the
descriptions are produced from the common input by one classical polynomial-time map
(uniformity). -/
def IsQPTProver (F : ℕ → TargetCircuit → Prover) : Prop :=
  (∀ lam C, (F lam C).Valid) ∧
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C, f (commonInput lam C) = (F lam C).encode

end QSampVerif
