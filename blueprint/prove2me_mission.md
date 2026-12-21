# Prove2Me Mission: Erdős Problem 778 Clique-Building Game (`clique_succ`, `clique_add_three`, `clique_density`)

- **Target**: `FormalConjectures/ErdosProblems/778.lean` (Malekshahian–Spiro, arXiv:2410.18304, Propositions 5, 6, 7, Remark 8, Theorem 1).
- **Card B1 (`CardB1_GameEngine.lean`)**: `FirstWins` engine (fuel invariance, `win`-monotonicity, edge-monotonicity / strategy-stealing, vertex-permutation invariance).
- **Card B2 (`CardB2_RamseyAndCliques.lean`)**: Elementary $R(3,3) \le 6$ and $R(3,4) \le 10$ plus clique-number lifting bounds when adding 1, 2, or 3 vertices.
- **Card B3 (`CardB3_CliqueSuccAndAddThree.lean`)**: Sub-board + pairing strategy-stealing proofs of `clique_succ` ($n \ge 2$) and `clique_add_three` ($n \ge 25$, via Remark 8 & $R(3,4) \le 10$).
- **Card B4 (`CardB4_Density.lean`)**: Asymptotic lower density `3 / 4 ≤ lowerDensity {n | ¬ AliceWinsClique n}` from `clique_succ` and `clique_add_three`.
