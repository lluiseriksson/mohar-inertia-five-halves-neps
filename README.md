# Breaking the $7/3$ Barrier in Mohar's Non-Positive Inertia Problem

Companion verification repository for:
> **Breaking the $7/3$ Barrier in Mohar's Non-Positive Inertia Problem: Non-Singular $\Omega(k^{5/2})$ NEPS Graphs, Clique-Splitting Compression, and the Discrete Chebyshev--Markov Law**  
> Lluís Eriksson (December 2026)

## Highlights
- **World-Record Non-Singular $\Omega(k^{5/2})$ Family:** Explicit regular graphs $G_m = \operatorname{NEPS}(K_m^{\otimes 8}, K_{m^2}; \mathcal{B}_9)$ of order $m^{10}$ ($82$ block-weight tuples, $|\mathcal{B}_9| = 289$; lifting via Clique-Splitting to equal-clique $\operatorname{NEPS}(K_m^{\otimes 10}; \mathcal{B}_{10})$ with $|\mathcal{B}_{10}| = 577$) with $n^0(G_m) = 0$ for all $m \ge 2$ and exact closed-form inertia
  $$n^-(G_m) = 31 m^4 - 93 m^3 + 107 m^2 - 49 m + 4 \qquad (\forall m \ge 4),$$
  strictly surpassing the $\Omega(k^{7/3})$ record of Elphick--Kumar--Pragada--Spier (`arXiv:2609.06319`).
- **Discrete Chebyshev--Markov Dual Law & Universal NEPS Upper Bound:** Exact primal--dual equality for all $(r, d)$ via a forward-difference product rule proving strict positivity of all dual multipliers $\lambda_t^* > 0$, yielding the non-asymptotic universal bound $r \le 1 + \frac{25}{9}d^2$ on all $r$-factor clique NEPS alongside unbounded LP exponents $\Theta(\sqrt{r}) \to \infty$.
- **Uncorrelated Layer-Design Barrier, Base-Graph Optimality, Simplicial Euler--Link Law, & Schur-Complement Rigidity.**

## Verification Layers
1. **Standalone `Init`-only Lean 4.36.0 (`lean/MoharInertia52.lean`, `lean/AuditAxioms.lean`):** 29 public theorems, zero `Mathlib`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.
2. **AST-audited Pure-Stdlib Zero-Float Verifier (`scripts/verify_zero_float.py`, `scripts/test_verify.py`):** 6/6 exact checks + 4/4 `pytest` tests (`MASTER_SHA256 = ee5bd681cea04e4c393ef43f60058ce2ac7764b65480b72210246dcfd502f36d`).

## Quick Reproduction
```bash
python3 scripts/verify_zero_float.py
pytest -q scripts/test_verify.py
cd lean && lean -o MoharInertia52.olean MoharInertia52.lean && LEAN_PATH=. lean AuditAxioms.lean
```

## License
MIT License.
