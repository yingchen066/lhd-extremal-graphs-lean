# Lax-Homomorphic Duality (`LHD`) — Unified Lean 4 Formalization (`v2.0.0`)

Machine-checked Lean 4 (`v4.36.0` + Mathlib4 `fc4f59e5`) formalization establishing **Lax-Homomorphic Duality (`LHD`)** as a unified mathematical discovery and certification framework across **seven pillars** (**26** `Challenge.lean` / `Solution.lean` theorems, **`0 sorry`**, **`0` custom axioms**, **`0 native_decide`**), combining formalizations/independent proofs of foundational literature results (`Ore 1961`, `BEFRS 1978` upper bound, `Erdős–Goodman–Pósa 1966` / `Bollobás 1976`, and `Tamura–Palacios–Petojević 2026` paths/trees results) with original theorems first presented in the companion manuscript [`paper/main.pdf`](paper/main.pdf):

## Seven Formalized Pillars

0. **Domain-Independent `LHD` Meta-Theorems I–III** (`LHDExtremalGraphs/LHDMetaTheory.lean`):
   - **Meta-Theorem I (`lhd_meta_primal_transfer`, `rigidity_lattice_uniqueness`)**: Primal quotient crystallization and lattice uniqueness under rigidity ratio $R = 2\varepsilon / \Delta < 1$.
   - **Meta-Theorem II (`lhd_meta_dual_fiber_packing_sos_iff`)**: Universal rank-1 Cauchy–Lagrange `LDL^T` fiber-packing Sum-of-Squares bound $|V| \bar{s}(\bar{s} - 1) \le |\Omega|$ with **exact `iff` equal-fiber partition criterion** (`s v = \bar{s}` everywhere and `Finset.univ.biUnion P = Ω`).
   - **Meta-Theorem III (`lhd_meta_variational_gini_peeling`)**: Universal `max`-free variational order-statistic Gini peeling bound.

1. **Written on the Wall II — Conjecture 133** (`LHDExtremalGraphs/WOW133.lean`, `GraphConjecture133.lean`):
   - `conjecture133_hasC4`, `c4Free_averageIndepNeighbors_sos_bound`, `conjecture133_of_radius_le_one`, `conjecture133_of_isTree`.

2. **Written on the Wall II — Conjecture 189** (`LHDExtremalGraphs/WOW189.lean`, `GraphConjecture189.lean`):
   - `ore_traceable` (formalizing Ore 1961), `conjecture189_of_ediam_le_two`, `conjecture189_of_isBipartite`, `conjecture189_of_isTree`, and the explicit $(3t-1)$-regular $C_7[K_t]$ clique blow-up family (`conjecture189_dirac_ore_obstruction`, pinned by exact adjacency `u ≠ v ∧ (u.1 = v.1 ∨ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)`).

3. **Written on the Wall II — Conjecture 40** (`LHDExtremalGraphs/WOW40.lean`, `GraphConjecture40.lean`):
   - Universal star-forest deficiency bound $b(G) + 2 \le 2 f(G)$ (`b_add_two_le_two_mul_largestInducedForestSize`), leaf-peeling reduction, and unconditional resolutions for traceable graphs (`conjecture40_of_pathCoverNumber_le_one`), Hamiltonian graphs (`conjecture40_of_isHamiltonian`), trees (`conjecture40_of_isTree`), unicyclic graphs $|E| \le |V|$ (`conjecture40_of_unicyclic`), bounded-path-cover bipartite graphs (`conjecture40_of_bipartite_pathCover_le_diff`), and all complete bipartite graphs $K_{m,n}$ (`conjecture40_completeBipartite`).

4. **Erdős Problem 561 & Erdős Problem 719** (`LHDExtremalGraphs/Erdos561.lean`, `LHDExtremalGraphs/Erdos719.lean`):
   - `erdos_561_upper`: Formalization of the Burr–Erdős–Faudree–Rousseau–Schelp (1978) constructive anti-diagonal star-forest size Ramsey upper bound.
   - `erdos_719_two` & `erdos_719_codim_le_two`: Independent neighborhood-matching proof of the classical $r = 2$ graph case (Erdős–Goodman–Pósa 1966 / Bollobás 1976) via $\min_v (d(v) - \nu(H[N(v)])) \le \lfloor n/2 \rfloor$ and explicit bipartite Turán witness, plus new unconditional resolution for all $r \ge 2, n \le r + 2$.

5. **Tree Hitting-Time Asymmetry (`arXiv:2610.05663`, Section 6)** (`LHDExtremalGraphs/TreeAsymmetry.lean`):
   - `tree_hittingTimeAsymmetry_eq_transmissionGini`: Self-contained first-principles Markov harmonic proof of $\mathcal{A}(T) = G(\pi_T)$ (cf. Tamura–Palacios–Petojević 2026 via effective resistance).
   - `pathGraph_hittingTimeAsymmetry_closed_forms`: Exact two-leaf peeling step $\mathcal{A}(P_{n+2}) - \mathcal{A}(P_n) = \frac{n(n+1)(n+2)}{3}$ yielding independent verification of Tamura–Palacios–Petojević's quartic formulas for $\mathcal{A}(P_{2m})$ and $\mathcal{A}(P_{2m+1})$.
   - `tree_variational_two_leaf_peeling_le` & `starGraph_hittingTimeAsymmetry_le_pathGraph_iff`: Universal `VD2` variational two-leaf peeling inequality and unconditional star-vs-path resolution $\mathcal{A}(S_n) \le \mathcal{A}(P_n)$ (`=` iff $n \le 3$).

6. **OEIS A217785 Arithmetic Polynomial Reducibility (`conjecture_4`)** (`LHDExtremalGraphs/OEIS217785.lean`, `OEIS/217785.lean`):
   - `oeis_a217785_conjecture_4_if_dir`: Unconditional Frobenius–Stickelberger proof that $s_n(x) = \sum_{j=0}^n (j+1) x^j$ is reducible modulo every prime $p$ whenever $n = 8 k (k + 1)$ ($k > 0$).

## Palomar Registry Surface & Axiom Hygiene

- `Challenge.lean`: Standalone challenge specification importing **only** Mathlib4 modules.
- `Solution.lean` & `comparator.json`: Verified `0 sorry` solution module discharging all 26 declarations in `Challenge.lean` under `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml`: Formalization metadata (`v0.4`).

```bash
lake --wfail build LHDExtremalGraphs Challenge Solution
lake env lean -DwarningAsError=true AxiomAudit.lean
```

Flagship manuscript: [`paper/main.pdf`](paper/main.pdf) (`paper/main.tex`).

## License

Apache License 2.0 (`LICENSE`).
