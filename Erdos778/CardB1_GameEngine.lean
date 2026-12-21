module

public import Erdos778.Defs

@[expose] public section

namespace Erdos778

/-! ### Private helpers -/

private lemma sdiff_insert_left_card {n : ℕ} {red blue : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ boardEdges n \ (red ∪ blue)) :
    (boardEdges n \ (insert e red ∪ blue)).card = (boardEdges n \ (red ∪ blue)).card - 1 := by
  have heq : boardEdges n \ (insert e red ∪ blue) = (boardEdges n \ (red ∪ blue)).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem he]

private lemma sdiff_insert_right_card {n : ℕ} {red blue : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ boardEdges n \ (red ∪ blue)) :
    (boardEdges n \ (red ∪ insert e blue)).card = (boardEdges n \ (red ∪ blue)).card - 1 := by
  have heq : boardEdges n \ (red ∪ insert e blue) = (boardEdges n \ (red ∪ blue)).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem he]

private lemma sym2_map_perm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Sym2 (Fin n)) :
    Sym2.map σ.symm (Sym2.map σ x) = x := by
  induction x using Sym2.ind with
  | _ a b => simp

private lemma sym2_map_perm_symm_right {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Sym2 (Fin n)) :
    Sym2.map σ (Sym2.map σ.symm x) = x := by
  induction x using Sym2.ind with
  | _ a b => simp

private lemma mem_boardEdges_map_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)) :
    Sym2.map σ e ∈ boardEdges n ↔ e ∈ boardEdges n := by
  induction e using Sym2.ind with
  | _ a b => simp [boardEdges]

private lemma boardEdges_sdiff_image_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (red blue : Finset (Sym2 (Fin n))) :
    boardEdges n \ (red.image (Sym2.map σ) ∪ blue.image (Sym2.map σ)) =
      (boardEdges n \ (red ∪ blue)).image (Sym2.map σ) := by
  ext e
  constructor
  · intro he
    rw [← sym2_map_perm_symm_right σ e] at he ⊢
    refine Finset.mem_image_of_mem _ ?_
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image] at he ⊢
    refine ⟨(mem_boardEdges_map_iff σ _).mp he.1, ?_⟩
    rintro (h | h)
    · exact he.2 (Or.inl ⟨_, h, rfl⟩)
    · exact he.2 (Or.inr ⟨_, h, rfl⟩)
  · intro he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image] at he₀ ⊢
    refine ⟨(mem_boardEdges_map_iff σ e₀).mpr he₀.1, ?_⟩
    rintro (⟨x, hx, hxeq⟩ | ⟨x, hx, hxeq⟩)
    · have : x = e₀ := by
        have := congr_arg (Sym2.map σ.symm) hxeq
        simpa [sym2_map_perm_symm] using this
      exact he₀.2 (Or.inl (this ▸ hx))
    · have : x = e₀ := by
        have := congr_arg (Sym2.map σ.symm) hxeq
        simpa [sym2_map_perm_symm] using this
      exact he₀.2 (Or.inr (this ▸ hx))

/-! ### Unfolding lemmas for `(1, 1)` games -/

theorem firstWins_of_free_empty {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {turn : Bool} {red blue : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (red ∪ blue) = ∅) :
    FirstWins n 1 1 win fuel turn red blue ↔ win red blue := by
  cases fuel with
  | zero => rfl
  | succ f =>
    rw [FirstWins, if_pos hfree]

/-- One-step unfolding on the first player's turn when at least one free edge remains. -/
theorem firstWins_one_step_true {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {red blue : Finset (Sym2 (Fin n))}
    (hfree : (boardEdges n \ (red ∪ blue)).Nonempty) :
    FirstWins n 1 1 win (fuel + 1) true red blue ↔
      ∃ e ∈ boardEdges n \ (red ∪ blue), FirstWins n 1 1 win fuel false (insert e red) blue := by
  have hne : boardEdges n \ (red ∪ blue) ≠ ∅ := hfree.ne_empty
  have hmin : min 1 (boardEdges n \ (red ∪ blue)).card = 1 :=
    min_eq_left hfree.card_pos
  rw [FirstWins, if_neg hne, if_pos rfl, hmin]
  constructor
  · rintro ⟨S, hSsub, hScard, hW⟩
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hScard
    refine ⟨e, hSsub (Finset.mem_singleton_self e), ?_⟩
    simpa [Finset.union_singleton] using hW
  · rintro ⟨e, he, hW⟩
    refine ⟨{e}, Finset.singleton_subset_iff.mpr he, Finset.card_singleton e, ?_⟩
    simpa [Finset.union_singleton] using hW

/-- One-step unfolding on the second player's turn when at least one free edge remains. -/
theorem firstWins_one_step_false {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel : ℕ} {red blue : Finset (Sym2 (Fin n))}
    (hfree : (boardEdges n \ (red ∪ blue)).Nonempty) :
    FirstWins n 1 1 win (fuel + 1) false red blue ↔
      ∀ e ∈ boardEdges n \ (red ∪ blue), FirstWins n 1 1 win fuel true red (insert e blue) := by
  have hne : boardEdges n \ (red ∪ blue) ≠ ∅ := hfree.ne_empty
  have hmin : min 1 (boardEdges n \ (red ∪ blue)).card = 1 :=
    min_eq_left hfree.card_pos
  rw [FirstWins, if_neg hne, if_neg Bool.false_ne_true, hmin]
  constructor
  · intro h e he
    simpa [Finset.union_singleton] using
      h {e} (Finset.singleton_subset_iff.mpr he) (Finset.card_singleton e)
  · intro h S hSsub hScard
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hScard
    simpa [Finset.union_singleton] using h e (hSsub (Finset.mem_singleton_self e))

/-! ### Fuel irrelevance -/

theorem firstWins_fuel_eq {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {fuel₁ fuel₂ : ℕ} {turn : Bool} {red blue : Finset (Sym2 (Fin n))}
    (h₁ : (boardEdges n \ (red ∪ blue)).card ≤ fuel₁)
    (h₂ : (boardEdges n \ (red ∪ blue)).card ≤ fuel₂) :
    FirstWins n 1 1 win fuel₁ turn red blue ↔ FirstWins n 1 1 win fuel₂ turn red blue := by
  generalize hk : (boardEdges n \ (red ∪ blue)).card = k
  induction k generalizing fuel₁ fuel₂ turn red blue with
  | zero =>
    have hfree : boardEdges n \ (red ∪ blue) = ∅ := Finset.card_eq_zero.mp hk
    rw [firstWins_of_free_empty hfree, firstWins_of_free_empty hfree]
  | succ k ih =>
    have hfree : (boardEdges n \ (red ∪ blue)).Nonempty :=
      Finset.card_pos.mp (by omega)
    cases fuel₁ with
    | zero => omega
    | succ f₁ =>
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        cases turn with
        | true =>
          rw [firstWins_one_step_true hfree, firstWins_one_step_true hfree]
          refine exists_congr fun e => and_congr_right fun he => ?_
          have hcard : (boardEdges n \ (insert e red ∪ blue)).card = k := by
            rw [sdiff_insert_left_card he, hk]
            rfl
          exact ih (by omega) (by omega) hcard
        | false =>
          rw [firstWins_one_step_false hfree, firstWins_one_step_false hfree]
          refine forall_congr' fun e => imp_congr_right fun he => ?_
          have hcard : (boardEdges n \ (red ∪ insert e blue)).card = k := by
            rw [sdiff_insert_right_card he, hk]
            rfl
          exact ih (by omega) (by omega) hcard

/-! ### Monotonicity in winning condition -/

theorem firstWins_mono_win {n : ℕ}
    {win₁ win₂ : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hwin : ∀ r b, win₁ r b → win₂ r b)
    {fuel : ℕ} {turn : Bool} {red blue : Finset (Sym2 (Fin n))} :
    FirstWins n 1 1 win₁ fuel turn red blue → FirstWins n 1 1 win₂ fuel turn red blue := by
  induction fuel generalizing turn red blue with
  | zero => exact hwin red blue
  | succ f ih =>
    intro h
    by_cases hfree : boardEdges n \ (red ∪ blue) = ∅
    · rw [firstWins_of_free_empty hfree] at h ⊢
      exact hwin red blue h
    · have hne : (boardEdges n \ (red ∪ blue)).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hfree
      cases turn with
      | true =>
        rw [firstWins_one_step_true hne] at h ⊢
        rcases h with ⟨e, he, hW⟩
        exact ⟨e, he, ih hW⟩
      | false =>
        rw [firstWins_one_step_false hne] at h ⊢
        intro e he
        exact ih (h e he)

/-! ### Strategy-stealing / edge monotonicity -/

private theorem firstWins_mono_edges_aux {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hwin : ∀ r₁ r₂ b₁ b₂, r₁ ⊆ r₂ → b₂ ⊆ b₁ → win r₁ b₁ → win r₂ b₂) :
    ∀ k : ℕ, ∀ {fuel₁ fuel₂ : ℕ} {red₁ red₂ blue₁ blue₂ : Finset (Sym2 (Fin n))},
      (boardEdges n \ (red₁ ∪ blue₁)).card + (boardEdges n \ (red₂ ∪ blue₂)).card = k →
      red₁ ⊆ red₂ → blue₂ ⊆ blue₁ →
      (boardEdges n \ (red₁ ∪ blue₁)).card ≤ fuel₁ →
      (boardEdges n \ (red₂ ∪ blue₂)).card ≤ fuel₂ →
      (∀ turn, FirstWins n 1 1 win fuel₁ turn red₁ blue₁ →
        FirstWins n 1 1 win fuel₂ turn red₂ blue₂) ∧
      (FirstWins n 1 1 win fuel₁ false red₁ blue₁ →
        FirstWins n 1 1 win fuel₂ true red₂ blue₂) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro fuel₁ fuel₂ red₁ red₂ blue₁ blue₂ hk hred hblue h₁ h₂
    have h_same_true :
        FirstWins n 1 1 win fuel₁ true red₁ blue₁ →
          FirstWins n 1 1 win fuel₂ true red₂ blue₂ := by
      intro h
      by_cases hfree₁ : boardEdges n \ (red₁ ∪ blue₁) = ∅
      · rw [firstWins_of_free_empty hfree₁] at h
        by_cases hfree₂ : boardEdges n \ (red₂ ∪ blue₂) = ∅
        · rw [firstWins_of_free_empty hfree₂]
          exact hwin red₁ red₂ blue₁ blue₂ hred hblue h
        · have hne₂ : (boardEdges n \ (red₂ ∪ blue₂)).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr hfree₂
          let e₂ := hne₂.choose
          have he₂ : e₂ ∈ boardEdges n \ (red₂ ∪ blue₂) := hne₂.choose_spec
          cases fuel₂ with
          | zero => have := hne₂.card_pos; omega
          | succ f₂ =>
            rw [firstWins_one_step_true hne₂]
            refine ⟨e₂, he₂, ?_⟩
            have hcard₂ : (boardEdges n \ (insert e₂ red₂ ∪ blue₂)).card =
                (boardEdges n \ (red₂ ∪ blue₂)).card - 1 := sdiff_insert_left_card he₂
            have hlt : (boardEdges n \ (red₁ ∪ blue₁)).card +
                (boardEdges n \ (insert e₂ red₂ ∪ blue₂)).card < k := by
              have := hne₂.card_pos; omega
            have hW₁ : FirstWins n 1 1 win fuel₁ false red₁ blue₁ :=
              (firstWins_of_free_empty hfree₁).mpr h
            exact (ih _ hlt rfl (hred.trans (Finset.subset_insert e₂ red₂)) hblue h₁ (by omega)).1
              false hW₁
      · have hne₁ : (boardEdges n \ (red₁ ∪ blue₁)).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hfree₁
        cases fuel₁ with
        | zero => have := hne₁.card_pos; omega
        | succ f₁ =>
          rw [firstWins_one_step_true hne₁] at h
          rcases h with ⟨e₁, he₁, hW₁⟩
          have hcard₁ : (boardEdges n \ (insert e₁ red₁ ∪ blue₁)).card =
              (boardEdges n \ (red₁ ∪ blue₁)).card - 1 := sdiff_insert_left_card he₁
          by_cases he₁_free₂ : e₁ ∈ boardEdges n \ (red₂ ∪ blue₂)
          · have hne₂ : (boardEdges n \ (red₂ ∪ blue₂)).Nonempty := ⟨e₁, he₁_free₂⟩
            cases fuel₂ with
            | zero => have := hne₂.card_pos; omega
            | succ f₂ =>
              rw [firstWins_one_step_true hne₂]
              refine ⟨e₁, he₁_free₂, ?_⟩
              have hcard₂ : (boardEdges n \ (insert e₁ red₂ ∪ blue₂)).card =
                  (boardEdges n \ (red₂ ∪ blue₂)).card - 1 := sdiff_insert_left_card he₁_free₂
              have hlt : (boardEdges n \ (insert e₁ red₁ ∪ blue₁)).card +
                  (boardEdges n \ (insert e₁ red₂ ∪ blue₂)).card < k := by
                have := hne₁.card_pos; have := hne₂.card_pos; omega
              exact (ih _ hlt rfl (Finset.insert_subset_insert e₁ hred) hblue
                (by omega) (by omega)).1 false hW₁
          · have he₁_mem : e₁ ∈ boardEdges n := (Finset.mem_sdiff.mp he₁).1
            have he₁_not₁ : e₁ ∉ red₁ ∪ blue₁ := (Finset.mem_sdiff.mp he₁).2
            have he₁_in₂ : e₁ ∈ red₂ ∪ blue₂ := by
              by_contra hnot
              exact he₁_free₂ (Finset.mem_sdiff.mpr ⟨he₁_mem, hnot⟩)
            have he₁_red₂ : e₁ ∈ red₂ := by
              rcases Finset.mem_union.mp he₁_in₂ with h | h
              · exact h
              · exact absurd (Finset.mem_union_right red₁ (hblue h)) he₁_not₁
            have hlt : (boardEdges n \ (insert e₁ red₁ ∪ blue₁)).card +
                (boardEdges n \ (red₂ ∪ blue₂)).card < k := by
              have := hne₁.card_pos; omega
            exact (ih _ hlt rfl (Finset.insert_subset he₁_red₂ hred) hblue (by omega) h₂).2 hW₁
    have h_same_false :
        FirstWins n 1 1 win fuel₁ false red₁ blue₁ →
          FirstWins n 1 1 win fuel₂ false red₂ blue₂ := by
      intro h
      by_cases hfree₂ : boardEdges n \ (red₂ ∪ blue₂) = ∅
      · rw [firstWins_of_free_empty hfree₂]
        by_cases hfree₁ : boardEdges n \ (red₁ ∪ blue₁) = ∅
        · rw [firstWins_of_free_empty hfree₁] at h
          exact hwin red₁ red₂ blue₁ blue₂ hred hblue h
        · have hne₁ : (boardEdges n \ (red₁ ∪ blue₁)).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr hfree₁
          let e₁ := hne₁.choose
          have he₁ : e₁ ∈ boardEdges n \ (red₁ ∪ blue₁) := hne₁.choose_spec
          cases fuel₁ with
          | zero => have := hne₁.card_pos; omega
          | succ f₁ =>
            rw [firstWins_one_step_false hne₁] at h
            have hW₁ := h e₁ he₁
            have hcard₁ : (boardEdges n \ (red₁ ∪ insert e₁ blue₁)).card =
                (boardEdges n \ (red₁ ∪ blue₁)).card - 1 := sdiff_insert_right_card he₁
            have hlt : (boardEdges n \ (red₁ ∪ insert e₁ blue₁)).card +
                (boardEdges n \ (red₂ ∪ blue₂)).card < k := by
              have := hne₁.card_pos; omega
            have hW₂ := (ih _ hlt rfl hred (hblue.trans (Finset.subset_insert e₁ blue₁))
              (by omega) h₂).1 true hW₁
            exact (firstWins_of_free_empty hfree₂).mp hW₂
      · have hne₂ : (boardEdges n \ (red₂ ∪ blue₂)).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hfree₂
        cases fuel₂ with
        | zero => have := hne₂.card_pos; omega
        | succ f₂ =>
          rw [firstWins_one_step_false hne₂]
          intro e₂ he₂
          have hcard₂ : (boardEdges n \ (red₂ ∪ insert e₂ blue₂)).card =
              (boardEdges n \ (red₂ ∪ blue₂)).card - 1 := sdiff_insert_right_card he₂
          by_cases he₂_free₁ : e₂ ∈ boardEdges n \ (red₁ ∪ blue₁)
          · have hne₁ : (boardEdges n \ (red₁ ∪ blue₁)).Nonempty := ⟨e₂, he₂_free₁⟩
            cases fuel₁ with
            | zero => have := hne₁.card_pos; omega
            | succ f₁ =>
              rw [firstWins_one_step_false hne₁] at h
              have hW₁ := h e₂ he₂_free₁
              have hcard₁ : (boardEdges n \ (red₁ ∪ insert e₂ blue₁)).card =
                  (boardEdges n \ (red₁ ∪ blue₁)).card - 1 := sdiff_insert_right_card he₂_free₁
              have hlt : (boardEdges n \ (red₁ ∪ insert e₂ blue₁)).card +
                  (boardEdges n \ (red₂ ∪ insert e₂ blue₂)).card < k := by
                have := hne₁.card_pos; have := hne₂.card_pos; omega
              exact (ih _ hlt rfl hred (Finset.insert_subset_insert e₂ hblue)
                (by omega) (by omega)).1 true hW₁
          · have he₂_mem : e₂ ∈ boardEdges n := (Finset.mem_sdiff.mp he₂).1
            have he₂_not₂ : e₂ ∉ red₂ ∪ blue₂ := (Finset.mem_sdiff.mp he₂).2
            have he₂_in₁ : e₂ ∈ red₁ ∪ blue₁ := by
              by_contra hnot
              exact he₂_free₁ (Finset.mem_sdiff.mpr ⟨he₂_mem, hnot⟩)
            have he₂_blue₁ : e₂ ∈ blue₁ := by
              rcases Finset.mem_union.mp he₂_in₁ with h | h
              · exact absurd (Finset.mem_union_left blue₂ (hred h)) he₂_not₂
              · exact h
            have hlt : (boardEdges n \ (red₁ ∪ blue₁)).card +
                (boardEdges n \ (red₂ ∪ insert e₂ blue₂)).card < k := by
              have := hne₂.card_pos; omega
            exact (ih _ hlt rfl hred (Finset.insert_subset he₂_blue₁ hblue) h₁ (by omega)).2 h
    have h_extra :
        FirstWins n 1 1 win fuel₁ false red₁ blue₁ →
          FirstWins n 1 1 win fuel₂ true red₂ blue₂ := by
      intro h
      by_cases hfree₂ : boardEdges n \ (red₂ ∪ blue₂) = ∅
      · rw [firstWins_of_free_empty hfree₂]
        exact (firstWins_of_free_empty hfree₂).mp (h_same_false h)
      · have hne₂ : (boardEdges n \ (red₂ ∪ blue₂)).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hfree₂
        let e₂ := hne₂.choose
        have he₂ : e₂ ∈ boardEdges n \ (red₂ ∪ blue₂) := hne₂.choose_spec
        cases fuel₂ with
        | zero => have := hne₂.card_pos; omega
        | succ f₂ =>
          rw [firstWins_one_step_true hne₂]
          refine ⟨e₂, he₂, ?_⟩
          have hcard₂ : (boardEdges n \ (insert e₂ red₂ ∪ blue₂)).card =
              (boardEdges n \ (red₂ ∪ blue₂)).card - 1 := sdiff_insert_left_card he₂
          have hlt : (boardEdges n \ (red₁ ∪ blue₁)).card +
              (boardEdges n \ (insert e₂ red₂ ∪ blue₂)).card < k := by
            have := hne₂.card_pos; omega
          exact (ih _ hlt rfl (hred.trans (Finset.subset_insert e₂ red₂)) hblue h₁ (by omega)).1
            false h
    refine ⟨?_, h_extra⟩
    intro turn
    cases turn with
    | true => exact h_same_true
    | false => exact h_same_false

/-- Strategy-stealing / edge monotonicity (same turn). -/
theorem firstWins_mono_edges {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hwin : ∀ r₁ r₂ b₁ b₂, r₁ ⊆ r₂ → b₂ ⊆ b₁ → win r₁ b₁ → win r₂ b₂)
    {fuel₁ fuel₂ : ℕ} {turn : Bool} {red₁ red₂ blue₁ blue₂ : Finset (Sym2 (Fin n))}
    (hred : red₁ ⊆ red₂) (hblue : blue₂ ⊆ blue₁)
    (h₁ : (boardEdges n \ (red₁ ∪ blue₁)).card ≤ fuel₁)
    (h₂ : (boardEdges n \ (red₂ ∪ blue₂)).card ≤ fuel₂) :
    FirstWins n 1 1 win fuel₁ turn red₁ blue₁ →
      FirstWins n 1 1 win fuel₂ turn red₂ blue₂ :=
  (firstWins_mono_edges_aux hwin _ rfl hred hblue h₁ h₂).1 turn

/-- Strategy-stealing / edge monotonicity (extra turn for the first player). -/
theorem firstWins_mono_edges_extra_turn {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hwin : ∀ r₁ r₂ b₁ b₂, r₁ ⊆ r₂ → b₂ ⊆ b₁ → win r₁ b₁ → win r₂ b₂)
    {fuel₁ fuel₂ : ℕ} {red₁ red₂ blue₁ blue₂ : Finset (Sym2 (Fin n))}
    (hred : red₁ ⊆ red₂) (hblue : blue₂ ⊆ blue₁)
    (h₁ : (boardEdges n \ (red₁ ∪ blue₁)).card ≤ fuel₁)
    (h₂ : (boardEdges n \ (red₂ ∪ blue₂)).card ≤ fuel₂) :
    FirstWins n 1 1 win fuel₁ false red₁ blue₁ →
      FirstWins n 1 1 win fuel₂ true red₂ blue₂ :=
  (firstWins_mono_edges_aux hwin _ rfl hred hblue h₁ h₂).2

/-! ### Permutation invariance -/

theorem firstWins_equiv_perm {n : ℕ}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (σ : Equiv.Perm (Fin n))
    (hwin : ∀ r b, win (r.image (Sym2.map σ)) (b.image (Sym2.map σ)) ↔ win r b)
    {fuel : ℕ} {turn : Bool} {red blue : Finset (Sym2 (Fin n))} :
    FirstWins n 1 1 win fuel turn (red.image (Sym2.map σ)) (blue.image (Sym2.map σ)) ↔
      FirstWins n 1 1 win fuel turn red blue := by
  induction fuel generalizing turn red blue with
  | zero => exact hwin red blue
  | succ f ih =>
    have hfree_eq := boardEdges_sdiff_image_perm σ red blue
    by_cases hfree : boardEdges n \ (red ∪ blue) = ∅
    · have hfree' : boardEdges n \ (red.image (Sym2.map σ) ∪ blue.image (Sym2.map σ)) = ∅ := by
        rw [hfree_eq, hfree, Finset.image_empty]
      rw [firstWins_of_free_empty hfree', firstWins_of_free_empty hfree]
      exact hwin red blue
    · have hne : (boardEdges n \ (red ∪ blue)).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hfree
      have hne' :
          (boardEdges n \ (red.image (Sym2.map σ) ∪ blue.image (Sym2.map σ))).Nonempty := by
        rw [hfree_eq]
        exact hne.image _
      cases turn with
      | true =>
        rw [firstWins_one_step_true hne', firstWins_one_step_true hne, hfree_eq]
        constructor
        · rintro ⟨e', he', hW⟩
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rw [← Finset.image_insert] at hW
          exact ⟨e, he, ih.mp hW⟩
        · rintro ⟨e, he, hW⟩
          refine ⟨Sym2.map σ e, Finset.mem_image_of_mem _ he, ?_⟩
          rw [← Finset.image_insert]
          exact ih.mpr hW
      | false =>
        rw [firstWins_one_step_false hne', firstWins_one_step_false hne, hfree_eq]
        constructor
        · intro h e he
          have hW := h (Sym2.map σ e) (Finset.mem_image_of_mem _ he)
          rw [← Finset.image_insert] at hW
          exact ih.mp hW
        · intro h e' he'
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rw [← Finset.image_insert]
          exact ih.mpr (h e he)

end Erdos778
