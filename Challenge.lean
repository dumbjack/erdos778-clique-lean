module

public import Erdos778.Defs

@[expose] public section

/-!
# Erdős Problem 778 — Clique-Building Game (`clique_succ`, `clique_add_three`, `clique_density`)

Human-auditable Palomar statement surface matching
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/778.lean`).
-/

namespace Erdos778

theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2) := by
  sorry

theorem erdos_778.variants.clique_add_three {n : ℕ} (hn : 25 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) := by
  sorry

theorem erdos_778.variants.clique_density :
    3 / 4 ≤ lowerDensity {n | ¬ AliceWinsClique n} := by
  sorry

end Erdos778
