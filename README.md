# LHD Extremal Graphs — Lean 4 Formalization (Wave 1)

Machine-checked Lean 4 (`v4.36.0` + Mathlib4 `fc4f59e5`) formalization of **Lax-Homomorphic Duality (`LHD`)** extremal graph bounds, structural resolutions, and tight boundary constructions for three open conjecture families in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

1. **Written on the Wall II — Conjecture 133** (`FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean`):
   $$\operatorname{rad}(G) + l(G)^{c_{C_4}(G)} \le \operatorname{path}(G).$$
   - `conjecture133.variants.hasC4` (`LHDExtremalChallenge.conjecture133_hasC4`): Universal resolution for all nontrivial connected graphs containing a 4-cycle via zero-chord geodesic induced paths.
   - `conjecture133.variants.c4Free_sos_bound` (`LHDExtremalChallenge.c4Free_averageIndepNeighbors_sos_bound`): Exact rank-1 `LDL^T` Cauchy–Lagrange Sum-of-Squares inequality $n \, l(G)(l(G) - 1) \le n(n - 1) - 2 |E(G)|$ for all $C_4$-free graphs, tight on $K_2, K_3, C_5$ and the Petersen graph (while $C_6$ is tight for Conjecture 133 itself).
   - `conjecture133.variants.radius_le_one` (`LHDExtremalChallenge.conjecture133_of_radius_le_one`): Universal resolution for all nontrivial connected graphs of radius $\le 1$.
   - `conjecture133.variants.isTree` (`LHDExtremalChallenge.conjecture133_of_isTree`): Universal resolution for all nontrivial finite trees via diametral midpoint eccentricity.

2. **Written on the Wall II — Conjecture 189** (`FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean`):
   $$\max_{v \in V(G)} \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G) \implies G \text{ has a Hamiltonian path}.$$
   - `conjecture189.variants.ore_traceable` (`LHDExtremalChallenge.ore_traceable`): Complete Lean 4 formalization of Ore's Hamiltonian Path Theorem via Pósa suffix-reversal and cycle rotation.
   - `conjecture189.variants.ediam_le_two` (`LHDExtremalChallenge.conjecture189_of_ediam_le_two`): Universal resolution for all nontrivial connected graphs of diameter $\le 2$.
   - `conjecture189.variants.isBipartite` & `conjecture189.variants.isTree` (`LHDExtremalChallenge.conjecture189_of_isBipartite`, `conjecture189_of_isTree`): Universal resolution for all nontrivial connected bipartite graphs (and trees) via parity rigidity and bipartite Pósa rotation.
   - `conjecture189.variants.blowup_C7_obstruction` & `conjecture189.variants.dirac_ore_obstruction` (`LHDExtremalChallenge.conjecture189_dirac_ore_obstruction`): Infinite $(3t - 1)$-regular tight boundary family $C_7[K_t]$ ($t \ge 1$) satisfying $\max_v \operatorname{dist}_{\mathrm{even}}(v) = 2t + 1 \le 1 + \sigma$ with unbounded vertex excess $|V| - 2\sigma = t + 2 \to \infty$ over the Dirac/Ore threshold.

3. **Erdős Problem 561 — Size Ramsey of Star Forests** (`FormalConjectures/ErdosProblems/561.lean`, Burr–Erdős–Faudree–Rousseau–Schelp 1978):
   - `erdos_561.variants.upper` (`LHDExtremalChallenge.erdos_561_upper`): Constructive primal host-graph upper bound
     $$\hat{r}\!\left(\bigsqcup_{i < s} K_{1, n_i}, \bigsqcup_{j < t} K_{1, m_j}\right) \le \sum_{k=2}^{s+t} \max_{(i+1)+(j+1)=k} (n_i + m_j - 1)$$
     via explicit star-forest witness $H = \bigsqcup_{k=2}^{s+t} K_{1, l_k}$ and prefix pigeonhole matching.

## Palomar Registry Surface & Axiom Hygiene

- `Challenge.lean`: Standalone challenge specification importing **only** Mathlib4 modules.
- `Solution.lean` & `comparator.json`: Verified `0 sorry` solution module discharging all 10 declarations in `Challenge.lean` under `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml`: Formalization metadata (`v0.4`).

All theorems compile with **`0 sorry`**, **`0` custom axioms**, and **`0 native_decide`**:

```bash
lake build
lake env lean AxiomAudit.lean
```

Companion manuscript: [`paper/main.pdf`](paper/main.pdf) (`paper/main.tex`).

## License

Apache License 2.0 (`LICENSE`).
