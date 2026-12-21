module

public import Erdos778.CardB3_CliqueSuccAndAddThree

@[expose] public section

open Filter

namespace Erdos778

private lemma three_le_ncard_of_mem {T : Set ℕ} {a b c : ℕ}
    (hfin : T.Finite)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    3 ≤ T.ncard := by
  have hsub : (({a, b, c} : Finset ℕ) : Set ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    simp [hab, hac, hbc]
  calc
    3 = ({a, b, c} : Finset ℕ).card := hcard.symm
    _ = (({a, b, c} : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ T.ncard := Set.ncard_le_ncard hsub hfin

/-- For every `k ≥ 25`, at least 3 of `{k, k + 1, k + 2, k + 3}` fail to be Alice wins. -/
private lemma block_ncard_ge_three (k : ℕ) (hk : 25 ≤ k) :
    3 ≤ ({n | ¬ AliceWinsClique n} ∩ Set.Ico k (k + 4)).ncard := by
  have hfin : ({n | ¬ AliceWinsClique n} ∩ Set.Ico k (k + 4)).Finite :=
    (Set.finite_Ico k (k + 4)).subset Set.inter_subset_right
  by_cases h0 : AliceWinsClique k
  · have h12 := erdos_778.variants.clique_succ (by omega) h0
    have h3 := erdos_778.variants.clique_add_three hk h0
    exact three_le_ncard_of_mem hfin (by omega) (by omega) (by omega)
      ⟨h12.1, by constructor <;> omega⟩ ⟨h12.2, by constructor <;> omega⟩ ⟨h3, by constructor <;> omega⟩
  · by_cases h1 : AliceWinsClique (k + 1)
    · have h23 := erdos_778.variants.clique_succ (by omega) h1
      exact three_le_ncard_of_mem hfin (by omega) (by omega) (by omega)
        ⟨h0, by constructor <;> omega⟩ ⟨h23.1, by constructor <;> omega⟩ ⟨h23.2, by constructor <;> omega⟩
    · by_cases h2 : AliceWinsClique (k + 2)
      · have h3 := (erdos_778.variants.clique_succ (by omega) h2).1
        exact three_le_ncard_of_mem hfin (by omega) (by omega) (by omega)
          ⟨h0, by constructor <;> omega⟩ ⟨h1, by constructor <;> omega⟩ ⟨h3, by constructor <;> omega⟩
      · exact three_le_ncard_of_mem hfin (by omega) (by omega) (by omega)
          ⟨h0, by constructor <;> omega⟩ ⟨h1, by constructor <;> omega⟩ ⟨h2, by constructor <;> omega⟩

/-- By induction on the number of 4-blocks starting at 25. -/
private lemma prefix_ncard_ge (q : ℕ) :
    3 * q ≤ ({n | ¬ AliceWinsClique n} ∩ Set.Iio (25 + 4 * q)).ncard := by
  induction q with
  | zero => simp
  | succ q ih =>
    set S : Set ℕ := {n | ¬ AliceWinsClique n}
    have hdisj :
        Disjoint (S ∩ Set.Iio (25 + 4 * q)) (S ∩ Set.Ico (25 + 4 * q) (25 + 4 * q + 4)) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx1 hx2
      have hlt : x < 25 + 4 * q := hx1.2
      have hle : 25 + 4 * q ≤ x := hx2.2.1
      omega
    have hunion :
        (S ∩ Set.Iio (25 + 4 * q)) ∪ (S ∩ Set.Ico (25 + 4 * q) (25 + 4 * q + 4)) ⊆
          S ∩ Set.Iio (25 + 4 * (q + 1)) := by
      intro x hx
      rcases hx with ⟨hS, hlt⟩ | ⟨hS, _, hlt⟩
      · exact ⟨hS, show x < 25 + 4 * (q + 1) by have : x < 25 + 4 * q := hlt; omega⟩
      · exact ⟨hS, show x < 25 + 4 * (q + 1) by omega⟩
    have hfin1 : (S ∩ Set.Iio (25 + 4 * q)).Finite :=
      (Set.finite_Iio _).subset Set.inter_subset_right
    have hfin2 : (S ∩ Set.Ico (25 + 4 * q) (25 + 4 * q + 4)).Finite :=
      (Set.finite_Ico _ _).subset Set.inter_subset_right
    have hfin_big : (S ∩ Set.Iio (25 + 4 * (q + 1))).Finite :=
      (Set.finite_Iio _).subset Set.inter_subset_right
    have hblock : 3 ≤ (S ∩ Set.Ico (25 + 4 * q) (25 + 4 * q + 4)).ncard :=
      block_ncard_ge_three (25 + 4 * q) (by omega)
    calc
      3 * (q + 1) = 3 * q + 3 := by omega
      _ ≤ (S ∩ Set.Iio (25 + 4 * q)).ncard +
            (S ∩ Set.Ico (25 + 4 * q) (25 + 4 * q + 4)).ncard :=
        Nat.add_le_add ih hblock
      _ = ((S ∩ Set.Iio (25 + 4 * q)) ∪
            (S ∩ Set.Ico (25 + 4 * q) (25 + 4 * q + 4))).ncard :=
        (Set.ncard_union_eq hdisj hfin1 hfin2).symm
      _ ≤ (S ∩ Set.Iio (25 + 4 * (q + 1))).ncard :=
        Set.ncard_le_ncard hunion hfin_big

private lemma ncard_Iio_nat (b : ℕ) : (Set.Iio b).ncard = b := by
  have h : Set.Iio b = (Finset.range b : Set ℕ) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

private lemma partialDensity_le_one (S : Set ℕ) (b : ℕ) :
    partialDensity S Set.univ b ≤ 1 := by
  unfold partialDensity
  apply div_le_one_of_le₀
  · exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_left (Set.Iio b) Set.inter_subset_right)
      ((Set.finite_Iio b).subset Set.inter_subset_right)
  · exact Nat.cast_nonneg _

private lemma partialDensity_ge_sub (b : ℕ) (hb : 28 ≤ b) :
    (3 : ℝ) / 4 - 21 / (b : ℝ) ≤ partialDensity {n | ¬ AliceWinsClique n} Set.univ b := by
  set S : Set ℕ := {n | ¬ AliceWinsClique n}
  set q : ℕ := (b - 25) / 4
  have hsub : S ∩ Set.Iio (25 + 4 * q) ⊆ S ∩ Set.Iio b :=
    Set.inter_subset_inter_right S (Set.Iio_subset_Iio (by omega))
  have hcount : 3 * q ≤ (S ∩ Set.Iio b).ncard :=
    le_trans (prefix_ncard_ge q)
      (Set.ncard_le_ncard hsub ((Set.finite_Iio b).subset Set.inter_subset_right))
  have hnum : (b : ℝ) - 28 ≤ 4 * (q : ℝ) := by
    have hnat : b - 28 ≤ 4 * q := by omega
    have hcast : ((b - 28 : ℕ) : ℝ) ≤ ((4 * q : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_sub hb] at hcast
    push_cast at hcast
    exact hcast
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlow : (3 : ℝ) / 4 - 21 / (b : ℝ) ≤ (3 * (q : ℝ)) / (b : ℝ) := by
    rw [sub_le_iff_le_add]
    field_simp
    linarith
  have hpd : partialDensity S Set.univ b = ((S ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
    unfold partialDensity
    rw [Set.inter_univ, Set.univ_inter, ncard_Iio_nat]
  rw [hpd]
  refine le_trans hlow ?_
  apply div_le_div_of_nonneg_right _ hb_pos.le
  exact_mod_cast hcount

theorem erdos_778.variants.clique_density :
    3 / 4 ≤ lowerDensity {n | ¬ AliceWinsClique n} := by
  set S : Set ℕ := {n | ¬ AliceWinsClique n}
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun b : ℕ => partialDensity S Set.univ b) :=
    ⟨1, eventually_atTop.mpr ⟨0, fun b _ => partialDensity_le_one S b⟩⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun b : ℕ => partialDensity S Set.univ b) :=
    hbdd.isCoboundedUnder_ge
  change (3 : ℝ) / 4 ≤ atTop.liminf (fun b : ℕ => partialDensity S Set.univ b)
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  have hdiff : (0 : ℝ) < 3 / 4 - a := by linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (21 / (3 / 4 - a))
  refine Filter.le_liminf_of_le hcobdd ?_
  filter_upwards [Filter.eventually_ge_atTop (max 28 N)] with b hb
  have hb28 : 28 ≤ b := le_trans (le_max_left _ _) hb
  have hbN : (N : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hb)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hmul : (21 : ℝ) ≤ (b : ℝ) * (3 / 4 - a) :=
    (div_le_iff₀ hdiff).mp (le_trans hN hbN)
  have h21 : 21 / (b : ℝ) ≤ 3 / 4 - a :=
    (div_le_iff₀ hb_pos).mpr (by linarith)
  have hge := partialDensity_ge_sub b hb28
  linarith

end Erdos778
