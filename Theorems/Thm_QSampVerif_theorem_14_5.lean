import Definitions.Def_QSampVerif_ClassicalVerifier
import Definitions.Def_QSampVerif_QDistinguisher
import Definitions.Def_QSampVerif_IsSubexpQFHE

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Chung, Cojocaru, Lee, Lin, *Classical Verification of Quantum Sampling with Negligible
Error*, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7), Theorem 14.5 (Classical
verification with negligible error), p.189 (PDF 190), as the formal version of Theorem 1.2
(p.2, PDF 3); operator-requested pinned-down version.

If some QFHE scheme satisfies Definition 3.20 with the bounds of Assumption 3.21, then there are
a classical PPT verifier `V`, a uniform QPT honest prover `P*` and a constant `c > 0` such that
* (correctness) for all `λ` beyond some `λ₀` and every target circuit `C`, the honest prover is
  rejected with probability at most `e^{−cλ}` and the verifier's output distribution is within
  total variation distance `e^{−cλ}` of `P_C`;
* (soundness) for every polynomial `q` there is `λ₀` such that for all `λ ≥ λ₀`, every target
  circuit `C`, every prover `P` and every quantum distinguisher `D`, both of size at most
  `q(λ + |C|)`, `D` distinguishes the verifier's output from `D_ideal` (a fresh sample of `P_C`
  with the actual acceptance probability `p`, else `⊥`) with advantage at most `e^{−cλ}`.

**Formalization Note.** The protocol is existentially quantified (Protocol 14.1 is its witness);
target circuits are Clifford+T layered circuits on `|0…0⟩`; "negligible" is `e^{−cλ}`, one `c`
for both clauses, fixed before the adversary's polynomial (paper.md decisions 2–13). -/
theorem theorem_14_5 :
    (∃ S : QFHEScheme, IsSubexpQFHE S) →
    ∃ (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover) (c : ℝ),
      V.IsPPT ∧ IsQPTProver Pstar ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V (Pstar lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V (Pstar lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V P lam C) (idealDist V P lam C) ≤ Real.exp (-(c * lam))) := by sorry

end QSampVerif
