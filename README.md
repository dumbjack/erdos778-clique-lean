# Erdős Problem #778 — Clique-Game Theorems (Lean 4)

**Attribution:** AI-generated Lean 4 formalization of the three clique-game theorems from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/778.lean), following the elementary proof in Malekshahian–Spiro (*On a Clique-Building Game of Erdős*, [arXiv:2410.18304](https://arxiv.org/abs/2410.18304), Propositions 5, 6, Remark 8, and Theorem 1).

## Formalized Theorems

All three statements match `FormalConjectures/ErdosProblems/778.lean` verbatim (see `Challenge.lean`, which intentionally uses `sorry` as the problem statement) and compile in `Solution.lean` with **0 `sorry`** and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `Erdos778.erdos_778.variants.clique_succ` (`n ≥ 2`):
   If Alice wins the $(1,1)$ clique-building game on $K_n$, then Alice cannot force a win on either $K_{n+1}$ or $K_{n+2}$ (a draw remains possible).
2. `Erdos778.erdos_778.variants.clique_add_three` (`n ≥ 25`):
   If Alice wins on $K_n$, then Alice cannot force a win on $K_{n+3}$ (a draw remains possible).
   *Proof note:* Uses Malekshahian–Spiro's Remark 8, which avoids the computer-assisted $R(4,5)=25$ bound and instead relies only on the elementary Ramsey bound $R(3,4) \le 10 \le 25$ together with a sub-board + pairing strategy-stealing argument.
3. `Erdos778.erdos_778.variants.clique_density`:
   $$\frac{3}{4} \le \underline{d}\bigl(\{n \in \mathbb{N} \mid \neg\,\mathrm{AliceWinsClique}(n)\}\bigr).$$

## Architecture (`prove2me` Blueprint)

- `Erdos778/Defs.lean` — Exact frozen definitions from `FormalConjectures/ErdosProblems/778.lean` and `Data/Set/Density.lean`.
- `Erdos778/CardB1_GameEngine.lean` — `(1,1)` game unfolding, fuel irrelevance, win-condition monotonicity, strategy-stealing edge monotonicity, and permutation invariance.
- `Erdos778/CardB2_RamseyAndCliques.lean` — Clique-number API, elementary Ramsey bounds $R(3,3) \le 6$ and $R(3,4) \le 10$, and 1-, 2-, and 3-vertex clique-number lifting bounds.
- `Erdos778/CardB3_CliqueSuccAndAddThree.lean` — Unified sub-board + pairing strategy-stealing theorem (`sub_board_pairing_steal`) proving `clique_succ` and `clique_add_three`.
- `Erdos778/CardB4_Density.lean` — 4-block counting induction and `Filter.liminf` lower bound proving `clique_density`.
- `Challenge.lean` / `Solution.lean` — Exact problem statement file and solution entry point.

## Build & Verify

```bash
lake build Erdos778 Solution
```

Tested on Lean `v4.36.0` (Mathlib4).

## Related work

[Palomar 2026-12-18-000124](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000124&version=1) already records proofs of these three clique-game statements. This repository provides an additional implementation and makes no priority claim.
