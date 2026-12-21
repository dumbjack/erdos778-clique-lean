module

public import Erdos778.CardB1_GameEngine
public import Erdos778.CardB2_RamseyAndCliques

@[expose] public section

namespace Erdos778

/-! ## Sub-board helpers -/

private abbrev blueWinSub (n : ℕ) : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop :=
  fun b r => (graphOf r).cliqueNum < (graphOf b).cliqueNum

private abbrev aliceWin (m : ℕ) : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop :=
  fun r b => (graphOf b).cliqueNum < (graphOf r).cliqueNum

private lemma blueWinSub_mono {n : ℕ} :
    ∀ b₁ b₂ r₁ r₂ : Finset (Sym2 (Fin n)),
      b₁ ⊆ b₂ → r₂ ⊆ r₁ → blueWinSub n b₁ r₁ → blueWinSub n b₂ r₂ := by
  intro b₁ b₂ r₁ r₂ hb hr h
  exact lt_of_le_of_lt (cliqueNum_mono hr) (lt_of_lt_of_le h (cliqueNum_mono hb))

private def innerEdges {n m : ℕ} (f : Fin n ↪ Fin m) : Finset (Sym2 (Fin m)) :=
  (boardEdges n).image (Sym2.map f)

private def pullEdges {n m : ℕ} (f : Fin n ↪ Fin m) (s : Finset (Sym2 (Fin m))) :
    Finset (Sym2 (Fin n)) :=
  (boardEdges n).filter fun e => Sym2.map f e ∈ s

private lemma sym2_map_injective {n m : ℕ} (f : Fin n ↪ Fin m) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨f.injective h1, f.injective h2⟩
      · exact Or.inr ⟨f.injective h1, f.injective h2⟩

private lemma innerEdges_subset_boardEdges {n m : ℕ} (f : Fin n ↪ Fin m) :
    innerEdges f ⊆ boardEdges m := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    simp [boardEdges] at he₀ ⊢
    exact he₀

private lemma mem_pullEdges {n m : ℕ} (f : Fin n ↪ Fin m)
    {s : Finset (Sym2 (Fin m))} {e : Sym2 (Fin n)} :
    e ∈ pullEdges f s ↔ e ∈ boardEdges n ∧ Sym2.map f e ∈ s := by
  simp [pullEdges]

private lemma pullEdges_empty {n m : ℕ} (f : Fin n ↪ Fin m) :
    pullEdges f ∅ = ∅ := by
  simp [pullEdges]

private lemma pullEdges_mono {n m : ℕ} (f : Fin n ↪ Fin m)
    {s₁ s₂ : Finset (Sym2 (Fin m))} (h : s₁ ⊆ s₂) :
    pullEdges f s₁ ⊆ pullEdges f s₂ := by
  intro e he
  rw [mem_pullEdges] at he ⊢
  exact ⟨he.1, h he.2⟩

private lemma pullEdges_insert_map {n m : ℕ} (f : Fin n ↪ Fin m)
    {e₀ : Sym2 (Fin n)} (he₀ : e₀ ∈ boardEdges n) (s : Finset (Sym2 (Fin m))) :
    pullEdges f (insert (Sym2.map f e₀) s) = insert e₀ (pullEdges f s) := by
  ext e
  simp only [mem_pullEdges, Finset.mem_insert]
  constructor
  · rintro ⟨he, hmap | hs⟩
    · exact Or.inl (sym2_map_injective f hmap)
    · exact Or.inr ⟨he, hs⟩
  · rintro (rfl | ⟨he, hs⟩)
    · exact ⟨he₀, Or.inl rfl⟩
    · exact ⟨he, Or.inr hs⟩

private lemma pullEdges_insert_notMem {n m : ℕ} (f : Fin n ↪ Fin m)
    {e : Sym2 (Fin m)} (he : e ∉ innerEdges f) (s : Finset (Sym2 (Fin m))) :
    pullEdges f (insert e s) = pullEdges f s := by
  ext e₀
  simp only [mem_pullEdges, Finset.mem_insert]
  constructor
  · rintro ⟨he₀, hmap | hs⟩
    · exfalso
      exact he (Finset.mem_image.mpr ⟨e₀, he₀, hmap⟩)
    · exact ⟨he₀, hs⟩
  · rintro ⟨he₀, hs⟩
    exact ⟨he₀, Or.inr hs⟩

private lemma pullEdges_cover {n m : ℕ} (f : Fin n ↪ Fin m)
    {red blue : Finset (Sym2 (Fin m))} (hfull : boardEdges m ⊆ red ∪ blue) :
    boardEdges n ⊆ pullEdges f blue ∪ pullEdges f red := by
  intro e₀ he₀
  have hm : Sym2.map f e₀ ∈ boardEdges m :=
    innerEdges_subset_boardEdges f (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩)
  rcases Finset.mem_union.mp (hfull hm) with hr | hb
  · exact Finset.mem_union_right _ ((mem_pullEdges f).mpr ⟨he₀, hr⟩)
  · exact Finset.mem_union_left _ ((mem_pullEdges f).mpr ⟨he₀, hb⟩)

private lemma pullEdges_image_subset {n m : ℕ} (f : Fin n ↪ Fin m)
    (s : Finset (Sym2 (Fin m))) :
    (pullEdges f s).image (Sym2.map f) ⊆ s := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
  exact ((mem_pullEdges f).mp he₀).2

private lemma cliqueNum_pullEdges_le {n m : ℕ} (hn : 1 ≤ n) (f : Fin n ↪ Fin m)
    (s : Finset (Sym2 (Fin m))) :
    (graphOf (pullEdges f s)).cliqueNum ≤ (graphOf s).cliqueNum := by
  rw [← cliqueNum_image_emb hn f (pullEdges f s)]
  exact cliqueNum_mono (pullEdges_image_subset f s)

private lemma sdiff_insert_card_lt {m : ℕ} {red blue : Finset (Sym2 (Fin m))}
    {e : Sym2 (Fin m)} (he : e ∈ boardEdges m \ (red ∪ blue)) :
    (boardEdges m \ (insert e red ∪ blue)).card = (boardEdges m \ (red ∪ blue)).card - 1 := by
  have heq : boardEdges m \ (insert e red ∪ blue) = (boardEdges m \ (red ∪ blue)).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem he]

private lemma sdiff_insert_right_card_lt {m : ℕ} {red blue : Finset (Sym2 (Fin m))}
    {e : Sym2 (Fin m)} (he : e ∈ boardEdges m \ (red ∪ blue)) :
    (boardEdges m \ (red ∪ insert e blue)).card = (boardEdges m \ (red ∪ blue)).card - 1 := by
  have heq : boardEdges m \ (red ∪ insert e blue) = (boardEdges m \ (red ∪ blue)).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem he]

/-! ## General Sub-Board + Pairing Strategy-Stealing Theorem -/

private theorem sub_board_pairing_steal {n m : ℕ} (f : Fin n ↪ Fin m)
    (P B₀ : Finset (Sym2 (Fin m))) (pair : Sym2 (Fin m) → Sym2 (Fin m))
    (hP_sub : P ⊆ boardEdges m \ innerEdges f)
    (hpair_mem : ∀ e ∈ P, pair e ∈ P)
    (hpair_ne : ∀ e ∈ P, pair e ≠ e)
    (hpair_invol : ∀ e ∈ P, pair (pair e) = e)
    (hfinal : ∀ red' blue' : Finset (Sym2 (Fin m)),
      red' ⊆ boardEdges m → blue' ⊆ boardEdges m → Disjoint red' blue' →
      B₀ ⊆ blue' →
      boardEdges m ⊆ red' ∪ blue' →
      blueWinSub n (pullEdges f blue') (pullEdges f red') →
      (∀ e ∈ P, e ∈ red' → pair e ∈ blue') →
      ¬ aliceWin m red' blue') :
    ∀ k : ℕ, ∀ {fuel : ℕ} {red blue : Finset (Sym2 (Fin m))},
      (boardEdges m \ (red ∪ blue)).card = k →
      k ≤ fuel →
      red ⊆ boardEdges m → blue ⊆ boardEdges m → Disjoint red blue →
      B₀ ⊆ blue →
      FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
        (pullEdges f blue) (pullEdges f red) →
      (∀ e ∈ P, e ∈ red → pair e ∈ blue) →
      ¬ FirstWins m 1 1 (aliceWin m) fuel true red blue := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro fuel red blue hk hfuel hred hblue hdisj hB₀ hsub hPinv hwin
    by_cases hfree : boardEdges m \ (red ∪ blue) = ∅
    · rw [firstWins_of_free_empty hfree] at hwin
      have hfull : boardEdges m ⊆ red ∪ blue := Finset.sdiff_eq_empty_iff_subset.mp hfree
      have hsub_empty : boardEdges n \ (pullEdges f blue ∪ pullEdges f red) = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (pullEdges_cover f hfull)
      rw [firstWins_of_free_empty hsub_empty] at hsub
      exact hfinal red blue hred hblue hdisj hB₀ hfull hsub hPinv hwin
    · have hne : (boardEdges m \ (red ∪ blue)).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hfree
      cases fuel with
      | zero => have := hne.card_pos; omega
      | succ fuel' =>
        rw [firstWins_one_step_true hne] at hwin
        rcases hwin with ⟨e, he, hwin'⟩
        have he_board : e ∈ boardEdges m := (Finset.mem_sdiff.mp he).1
        have he_not_rb : e ∉ red ∪ blue := (Finset.mem_sdiff.mp he).2
        have he_not_red : e ∉ red := fun h => he_not_rb (Finset.mem_union_left _ h)
        have he_not_blue : e ∉ blue := fun h => he_not_rb (Finset.mem_union_right _ h)
        have hred' : insert e red ⊆ boardEdges m := Finset.insert_subset he_board hred
        have hdisj' : Disjoint (insert e red) blue :=
          Finset.disjoint_insert_left.mpr ⟨he_not_blue, hdisj⟩
        have hcard1 : (boardEdges m \ (insert e red ∪ blue)).card = k - 1 := by
          rw [sdiff_insert_card_lt he, hk]
        -- Helper to finish when free' is empty
        have hPinv_of_pair_blue : (e ∈ P → pair e ∈ blue) →
            ∀ x ∈ P, x ∈ insert e red → pair x ∈ blue := by
          intro heP x hx hxred
          rcases Finset.mem_insert.mp hxred with rfl | hxred
          · exact heP hx
          · exact hPinv x hx hxred
        by_cases hfree' : boardEdges m \ (insert e red ∪ blue) = ∅
        · rw [firstWins_of_free_empty hfree'] at hwin'
          have hfull' : boardEdges m ⊆ insert e red ∪ blue :=
            Finset.sdiff_eq_empty_iff_subset.mp hfree'
          have hsub_empty' : boardEdges n \ (pullEdges f blue ∪ pullEdges f (insert e red)) = ∅ :=
            Finset.sdiff_eq_empty_iff_subset.mpr (pullEdges_cover f hfull')
          have hblue_win' : blueWinSub n (pullEdges f blue) (pullEdges f (insert e red)) := by
            by_cases hein : e ∈ innerEdges f
            · rcases Finset.mem_image.mp hein with ⟨e₀, he₀, rfl⟩
              have he₀_free : e₀ ∈ boardEdges n \ (pullEdges f blue ∪ pullEdges f red) := by
                simp only [Finset.mem_sdiff, Finset.mem_union, mem_pullEdges]
                refine ⟨he₀, ?_⟩
                rintro (⟨_, hb⟩ | ⟨_, hr⟩)
                · exact he_not_blue hb
                · exact he_not_red hr
              have hne_sub : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).Nonempty :=
                ⟨e₀, he₀_free⟩
              have hcard_le : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).card ≤
                  (boardEdges n).card := Finset.card_le_card Finset.sdiff_subset
              obtain ⟨fsub, hfsub⟩ : ∃ fsub, (boardEdges n).card = fsub + 1 := by
                have h1 := hne_sub.card_pos; have h2 : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).card ≤ (boardEdges n).card := Finset.card_le_card Finset.sdiff_subset; exact ⟨(boardEdges n).card - 1, by omega⟩
              rw [hfsub, firstWins_one_step_false hne_sub] at hsub
              have hsub1 := hsub e₀ he₀_free
              rw [← pullEdges_insert_map f he₀ red] at hsub1
              exact (firstWins_of_free_empty hsub_empty').mp hsub1
            · rw [pullEdges_insert_notMem f hein red] at hsub_empty' ⊢
              exact (firstWins_of_free_empty hsub_empty').mp hsub
          have heP_blue : e ∈ P → pair e ∈ blue := by
            intro heP
            have hpmem : pair e ∈ boardEdges m :=
              (Finset.mem_sdiff.mp (hP_sub (hpair_mem e heP))).1
            rcases Finset.mem_union.mp (hfull' hpmem) with hpr | hpb
            · rcases Finset.mem_insert.mp hpr with hpeq | hpr
              · exact absurd hpeq (hpair_ne e heP)
              · exfalso
                have := hPinv (pair e) (hpair_mem e heP) hpr
                rw [hpair_invol e heP] at this
                exact he_not_blue this
            · exact hpb
          exact hfinal (insert e red) blue hred' hblue hdisj' hB₀ hfull' hblue_win'
            (hPinv_of_pair_blue heP_blue) hwin'
        · -- free' is nonempty: Blue chooses a response b ∈ free'
          have hne' : (boardEdges m \ (insert e red ∪ blue)).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr hfree'
          cases fuel' with
          | zero => have := hne'.card_pos; omega
          | succ fuel'' =>
            rw [firstWins_one_step_false hne'] at hwin'
            -- Helper to close using IH once Blue picks b ∈ free'
            have hstep : ∀ b ∈ boardEdges m \ (insert e red ∪ blue),
                FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
                  (pullEdges f (insert b blue)) (pullEdges f (insert e red)) →
                (∀ x ∈ P, x ∈ insert e red → pair x ∈ insert b blue) →
                False := by
              intro b hb hsub'' hPinv''
              have hb_board : b ∈ boardEdges m := (Finset.mem_sdiff.mp hb).1
              have hb_not : b ∉ insert e red ∪ blue := (Finset.mem_sdiff.mp hb).2
              have hblue'' : insert b blue ⊆ boardEdges m := Finset.insert_subset hb_board hblue
              have hdisj'' : Disjoint (insert e red) (insert b blue) :=
                Finset.disjoint_insert_right.mpr
                  ⟨fun h => hb_not (Finset.mem_union_left _ h), hdisj'⟩
              have hcard2 : (boardEdges m \ (insert e red ∪ insert b blue)).card = k - 2 := by
                rw [sdiff_insert_right_card_lt hb, hcard1]
                omega
              have hlt : k - 2 < k := by have := hne.card_pos; omega
              exact ih (k - 2) hlt hcard2 (by omega) hred' hblue'' hdisj''
                (hB₀.trans (Finset.subset_insert b blue)) hsub'' hPinv'' (hwin' b hb)
            -- Case split on e
            by_cases hein : e ∈ innerEdges f
            · -- Case 1: e ∈ innerEdges f
              have he_not_P : e ∉ P := fun h => (Finset.mem_sdiff.mp (hP_sub h)).2 hein
              rcases Finset.mem_image.mp hein with ⟨e₀, he₀, rfl⟩
              have he₀_free : e₀ ∈ boardEdges n \ (pullEdges f blue ∪ pullEdges f red) := by
                simp only [Finset.mem_sdiff, Finset.mem_union, mem_pullEdges]
                refine ⟨he₀, ?_⟩
                rintro (⟨_, hb⟩ | ⟨_, hr⟩)
                · exact he_not_blue hb
                · exact he_not_red hr
              have hne_sub : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).Nonempty :=
                ⟨e₀, he₀_free⟩
              obtain ⟨fsub, hfsub⟩ : ∃ fsub, (boardEdges n).card = fsub + 1 := by
                have h1 := hne_sub.card_pos; have h2 : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).card ≤ (boardEdges n).card := Finset.card_le_card Finset.sdiff_subset; exact ⟨(boardEdges n).card - 1, by omega⟩
              rw [hfsub, firstWins_one_step_false hne_sub] at hsub
              have hsub1 := hsub e₀ he₀_free
              rw [← pullEdges_insert_map f he₀ red] at hsub1
              by_cases hsub_free :
                  boardEdges n \ (pullEdges f blue ∪ pullEdges f (insert (Sym2.map f e₀) red)) = ∅
              · -- Sub-board is already full! Pick ANY b ∈ free'
                obtain ⟨b, hb⟩ := hne'
                have hwin_sub : blueWinSub n (pullEdges f blue)
                    (pullEdges f (insert (Sym2.map f e₀) red)) :=
                  (firstWins_of_free_empty hsub_free).mp hsub1
                have hsub_full2 :
                    boardEdges n \ (pullEdges f (insert b blue) ∪
                      pullEdges f (insert (Sym2.map f e₀) red)) = ∅ := by
                  rw [Finset.sdiff_eq_empty_iff_subset] at hsub_free ⊢
                  exact hsub_free.trans (Finset.union_subset_union_left
                    (pullEdges_mono f (Finset.subset_insert b blue)))
                have hsub'' : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
                    (pullEdges f (insert b blue)) (pullEdges f (insert (Sym2.map f e₀) red)) := by
                  rw [firstWins_of_free_empty hsub_full2]
                  exact blueWinSub_mono _ _ _ _ (pullEdges_mono f (Finset.subset_insert b blue))
                    Finset.Subset.rfl hwin_sub
                refine hstep b hb hsub'' ?_
                intro x hx hxred
                rcases Finset.mem_insert.mp hxred with rfl | hxred
                · exact absurd hx he_not_P
                · exact Finset.mem_insert_of_mem (hPinv x hx hxred)
              · -- Sub-board has a free edge: Blue plays its winning move b₀ in K_n
                have hne_sub' :
                    (boardEdges n \ (pullEdges f blue ∪
                      pullEdges f (insert (Sym2.map f e₀) red))).Nonempty :=
                  Finset.nonempty_iff_ne_empty.mpr hsub_free
                have hcard_sub' :
                    (boardEdges n \ (pullEdges f blue ∪
                      pullEdges f (insert (Sym2.map f e₀) red))).card ≤ fsub := by
                  have h1 : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).card ≤
                      (boardEdges n).card := Finset.card_le_card Finset.sdiff_subset
                  have h2 : (boardEdges n \ (pullEdges f blue ∪ insert e₀ (pullEdges f red))).card =
                      (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).card - 1 :=
                    sdiff_insert_right_card_lt he₀_free
                  rw [← pullEdges_insert_map f he₀ red] at h2
                  have := hne_sub.card_pos
                  omega
                cases fsub with
                | zero => have := hne_sub'.card_pos; omega
                | succ fsub' =>
                  rw [firstWins_one_step_true hne_sub'] at hsub1
                  rcases hsub1 with ⟨b₀, hb₀, hsub2⟩
                  have hb₀_board : b₀ ∈ boardEdges n := (Finset.mem_sdiff.mp hb₀).1
                  have hb₀_not : b₀ ∉ pullEdges f blue ∪ pullEdges f (insert (Sym2.map f e₀) red) :=
                    (Finset.mem_sdiff.mp hb₀).2
                  have hb_free : Sym2.map f b₀ ∈ boardEdges m \ (insert (Sym2.map f e₀) red ∪ blue) := by
                    refine Finset.mem_sdiff.mpr ⟨innerEdges_subset_boardEdges f
                      (Finset.mem_image.mpr ⟨b₀, hb₀_board, rfl⟩), ?_⟩
                    intro hmem
                    rcases Finset.mem_union.mp hmem with hr | hb
                    · exact hb₀_not (Finset.mem_union_right _ ((mem_pullEdges f).mpr ⟨hb₀_board, hr⟩))
                    · exact hb₀_not (Finset.mem_union_left _ ((mem_pullEdges f).mpr ⟨hb₀_board, hb⟩))
                  rw [← pullEdges_insert_map f hb₀_board blue] at hsub2
                  have hsub'' : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
                      (pullEdges f (insert (Sym2.map f b₀) blue))
                      (pullEdges f (insert (Sym2.map f e₀) red)) := by
                    have hle1 : (boardEdges n \ (pullEdges f (insert (Sym2.map f b₀) blue) ∪
                        pullEdges f (insert (Sym2.map f e₀) red))).card ≤ fsub' := by
                      have hdrop := sdiff_insert_card_lt hb₀
                      rw [← pullEdges_insert_map f hb₀_board blue] at hdrop
                      have := hne_sub'.card_pos
                      omega
                    have hle2 : (boardEdges n \ (pullEdges f (insert (Sym2.map f b₀) blue) ∪
                        pullEdges f (insert (Sym2.map f e₀) red))).card ≤ (boardEdges n).card :=
                      Finset.card_le_card Finset.sdiff_subset
                    exact (firstWins_fuel_eq hle1 hle2).mp hsub2
                  refine hstep (Sym2.map f b₀) hb_free hsub'' ?_
                  intro x hx hxred
                  rcases Finset.mem_insert.mp hxred with rfl | hxred
                  · exact absurd hx he_not_P
                  · exact Finset.mem_insert_of_mem (hPinv x hx hxred)
            · -- Case 2: e ∉ innerEdges f
              have hpull_red : pullEdges f (insert e red) = pullEdges f red :=
                pullEdges_insert_notMem f hein red
              by_cases heP : e ∈ P ∧ pair e ∉ blue
              · -- Case 2a: e ∈ P and pair e is free -> Blue claims pair e!
                have hpmem : pair e ∈ boardEdges m :=
                  (Finset.mem_sdiff.mp (hP_sub (hpair_mem e heP.1))).1
                have hp_not_red : pair e ∉ red := by
                  intro hpr
                  have := hPinv (pair e) (hpair_mem e heP.1) hpr
                  rw [hpair_invol e heP.1] at this
                  exact he_not_blue this
                have hp_free : pair e ∈ boardEdges m \ (insert e red ∪ blue) := by
                  refine Finset.mem_sdiff.mpr ⟨hpmem, ?_⟩
                  simp [hpair_ne e heP.1, hp_not_red, heP.2]
                have hpull_blue : pullEdges f (insert (pair e) blue) = pullEdges f blue :=
                  pullEdges_insert_notMem f (Finset.mem_sdiff.mp (hP_sub (hpair_mem e heP.1))).2 blue
                refine hstep (pair e) hp_free (by rw [hpull_blue, hpull_red]; exact hsub) ?_
                intro x hx hxred
                rcases Finset.mem_insert.mp hxred with rfl | hxred
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hPinv x hx hxred)
              · -- Case 2b: e ∉ innerEdges f, and (e ∈ P → pair e ∈ blue). Pick ANY b ∈ free'!
                obtain ⟨b, hb⟩ := hne'
                have hsub'' : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
                    (pullEdges f (insert b blue)) (pullEdges f (insert e red)) := by
                  rw [hpull_red]
                  exact firstWins_mono_edges blueWinSub_mono
                    (pullEdges_mono f (Finset.subset_insert b blue)) Finset.Subset.rfl
                    (Finset.card_le_card Finset.sdiff_subset)
                    (Finset.card_le_card Finset.sdiff_subset) hsub
                refine hstep b hb hsub'' ?_
                intro x hx hxred
                rcases Finset.mem_insert.mp hxred with rfl | hxred
                · have hpb : pair x ∈ blue := by
                    by_contra hnb
                    exact heP ⟨hx, hnb⟩
                  exact Finset.mem_insert_of_mem hpb
                · exact Finset.mem_insert_of_mem (hPinv x hx hxred)

/-! ## Embedding helpers avoiding 1, 2, or 3 vertices -/

private lemma exists_emb_avoid_finset {n m : ℕ} (S : Finset (Fin m))
    (hcard : (Finset.univ \ S).card = n) :
    ∃ f : Fin n ↪ Fin m, ∀ x : Fin m, x ∈ Finset.univ.image f ↔ x ∉ S := by
  let A : Finset (Fin m) := Finset.univ \ S
  have hA : Fintype.card A = n := by rw [Fintype.card_coe]; exact hcard
  let e : A ≃ Fin n := Fintype.equivFinOfCardEq hA
  let f : Fin n ↪ Fin m :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  refine ⟨f, fun x => ?_⟩
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (Finset.mem_sdiff.mp (e.symm i).property).2
  · intro hx
    have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    exact Finset.mem_image.mpr ⟨e ⟨x, hxA⟩, Finset.mem_univ _, by change (e.symm (e ⟨x, hxA⟩)).val = x; simp⟩

private lemma filter_avoid_subset_image_pullEdges {n m : ℕ} (f : Fin n ↪ Fin m)
    (S : Finset (Fin m)) (hf : ∀ x : Fin m, x ∈ Finset.univ.image f ↔ x ∉ S)
    {s : Finset (Sym2 (Fin m))} (hs : s ⊆ boardEdges m) :
    s.filter (fun e => ∀ v ∈ S, v ∉ e) ⊆ (pullEdges f s).image (Sym2.map f) := by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨hes, hnotS⟩
  have hboard : e ∈ boardEdges m := hs hes
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [boardEdges] using hboard
    have ha : a ∉ S := fun haS => hnotS a haS (by simp)
    have hb : b ∉ S := fun hbS => hnotS b hbS (by simp)
    rcases Finset.mem_image.mp ((hf a).mpr ha) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ((hf b).mpr hb) with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hab (congrArg f h)
    refine Finset.mem_image.mpr ⟨s(i, j), (mem_pullEdges f).mpr ⟨by simp [boardEdges, hij], ?_⟩, ?_⟩
    · simpa [Sym2.map_mk] using hes
    · simp [Sym2.map_mk]

private lemma aliceWins_first_move_on_sub {n m : ℕ} (f : Fin n ↪ Fin m)
    (h : AliceWinsClique n) (hn : 2 ≤ n) :
    ∃ e₀ ∈ boardEdges n,
      FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false {e₀} ∅ := by
  have hne : (boardEdges n \ (∅ ∪ ∅)).Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [boardEdges]
  have hcard : (boardEdges n).card = (boardEdges n).card - 1 + 1 := by
    have : 0 < (boardEdges n).card := by simpa using hne.card_pos
    omega
  unfold AliceWinsClique BiasedFirstWins at h
  rw [hcard, firstWins_one_step_true hne] at h
  rcases h with ⟨e₀, he₀, h1⟩
  have he₀_board : e₀ ∈ boardEdges n := (Finset.mem_sdiff.mp he₀).1
  refine ⟨e₀, he₀_board, ?_⟩
  have hle1 : (boardEdges n \ ({e₀} ∪ ∅)).card ≤ (boardEdges n).card - 1 := by
    have hd := sdiff_insert_card_lt he₀
    simpa using hd.le
  have hle2 : (boardEdges n \ ({e₀} ∪ ∅)).card ≤ (boardEdges n).card :=
    Finset.card_le_card Finset.sdiff_subset
  exact (firstWins_fuel_eq hle1 hle2).mp (by simpa using h1)

/-! ## Proof of `clique_succ` (`k = 1` and `k = 2`) -/

private theorem not_aliceWins_add_one {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) := by
  intro h1
  have hne0 : (boardEdges (n + 1) \ (∅ ∪ ∅)).Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [boardEdges]
  have hcard0 : (boardEdges (n + 1)).card = (boardEdges (n + 1)).card - 1 + 1 := by
    have : 0 < (boardEdges (n + 1)).card := by simpa using hne0.card_pos
    omega
  unfold AliceWinsClique BiasedFirstWins at h1
  rw [hcard0, firstWins_one_step_true hne0] at h1
  rcases h1 with ⟨e₁, he₁, h2⟩
  have he₁_board : e₁ ∈ boardEdges (n + 1) := (Finset.mem_sdiff.mp he₁).1
  induction e₁ using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [boardEdges] using he₁_board
    have hcardS : (Finset.univ \ ({u} : Finset (Fin (n + 1)))).card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
      omega
    obtain ⟨f, hf⟩ := exists_emb_avoid_finset ({u} : Finset (Fin (n + 1))) hcardS
    obtain ⟨b₀, hb₀, hsub⟩ := aliceWins_first_move_on_sub f h hn
    have hb_not_e₁ : Sym2.map f b₀ ≠ s(u, v) := by
      intro heq
      induction b₀ using Sym2.ind with
      | _ a b =>
        have hu_mem : u ∈ Sym2.map f s(a, b) := by rw [heq]; simp
        simp only [Sym2.map_mk, Sym2.mem_iff] at hu_mem
        rcases hu_mem with hfa | hfb
        · exact ((hf u).mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hfa.symm⟩)) (by simp)
        · exact ((hf u).mp (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hfb.symm⟩)) (by simp)
    have hb_free : Sym2.map f b₀ ∈ boardEdges (n + 1) \ (insert s(u, v) ∅ ∪ ∅) := by
      refine Finset.mem_sdiff.mpr ⟨innerEdges_subset_boardEdges f
        (Finset.mem_image.mpr ⟨b₀, hb₀, rfl⟩), ?_⟩
      simp [hb_not_e₁]
    have hne1 : (boardEdges (n + 1) \ (insert s(u, v) ∅ ∪ ∅)).Nonempty := ⟨Sym2.map f b₀, hb_free⟩
    have hcard1 : (boardEdges (n + 1)).card - 1 = (boardEdges (n + 1)).card - 2 + 1 := by
      have hdrop := sdiff_insert_card_lt he₁
      have hpos := hne1.card_pos
      have : (boardEdges (n + 1) \ (∅ ∪ ∅)).card = (boardEdges (n + 1)).card := by simp
      omega
    rw [hcard1, firstWins_one_step_false hne1] at h2
    have h3 := h2 (Sym2.map f b₀) (by simpa using hb_free)
    have he₁_notin : s(u, v) ∉ innerEdges f := by
      intro hin
      rcases Finset.mem_image.mp hin with ⟨e₀, _, heq⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hu_mem : u ∈ Sym2.map f s(a, b) := by rw [heq]; simp
        simp only [Sym2.map_mk, Sym2.mem_iff] at hu_mem
        rcases hu_mem with hfa | hfb
        · exact ((hf u).mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hfa.symm⟩)) (by simp)
        · exact ((hf u).mp (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hfb.symm⟩)) (by simp)
    have hpull_red : pullEdges f (insert s(u, v) ∅) = ∅ := by
      rw [pullEdges_insert_notMem f he₁_notin ∅, pullEdges_empty]
    have hpull_blue : pullEdges f (insert (Sym2.map f b₀) ∅) = {b₀} := by
      rw [pullEdges_insert_map f hb₀ ∅, pullEdges_empty]; rfl
    refine sub_board_pairing_steal f ∅ ∅ id (by simp) (by simp) (by simp) (by simp)
      ?_ (boardEdges (n + 1) \ (insert s(u, v) ∅ ∪ insert (Sym2.map f b₀) ∅)).card rfl ?_
      (Finset.singleton_subset_iff.mpr he₁_board) (Finset.singleton_subset_iff.mpr (innerEdges_subset_boardEdges f (Finset.mem_image.mpr ⟨b₀, hb₀, rfl⟩)))
      (by simp [hb_not_e₁.symm]) (by simp) (by rw [hpull_blue, hpull_red]; exact hsub) (by simp) h3
    · intro red' blue' hred' _ _ _ _ hbw _
      have hfilt : red'.filter (fun e => u ∉ e) ⊆ (pullEdges f red').image (Sym2.map f) := by
        have := filter_avoid_subset_image_pullEdges f {u} hf hred'
        simpa using this
      have h1 : (graphOf red').cliqueNum ≤ (graphOf (pullEdges f red')).cliqueNum + 1 := by
        calc (graphOf red').cliqueNum
            ≤ (graphOf (red'.filter fun e => u ∉ e)).cliqueNum + 1 :=
              cliqueNum_add_one_vertex red' u
          _ ≤ (graphOf ((pullEdges f red').image (Sym2.map f))).cliqueNum + 1 :=
              Nat.add_le_add_right (cliqueNum_mono hfilt) 1
          _ = (graphOf (pullEdges f red')).cliqueNum + 1 := by
              rw [cliqueNum_image_emb (by omega) f]
      have h2 : (graphOf (pullEdges f blue')).cliqueNum ≤ (graphOf blue').cliqueNum :=
        cliqueNum_pullEdges_le (by omega) f blue'
      unfold aliceWin blueWinSub at *
      omega
    · have hdrop1 := sdiff_insert_card_lt he₁
      have hdrop2 := sdiff_insert_right_card_lt (by simpa using hb_free :
        Sym2.map f b₀ ∈ boardEdges (n + 1) \ (insert s(u, v) ∅ ∪ ∅))
      have : (boardEdges (n + 1) \ (∅ ∪ ∅)).card = (boardEdges (n + 1)).card := by simp
      omega

private theorem not_aliceWins_add_two {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 2) := by
  intro h1
  have hne0 : (boardEdges (n + 2) \ (∅ ∪ ∅)).Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [boardEdges]
  have hcard0 : (boardEdges (n + 2)).card = (boardEdges (n + 2)).card - 1 + 1 := by
    have : 0 < (boardEdges (n + 2)).card := by simpa using hne0.card_pos
    omega
  unfold AliceWinsClique BiasedFirstWins at h1
  rw [hcard0, firstWins_one_step_true hne0] at h1
  rcases h1 with ⟨e₁, he₁, h2⟩
  have he₁_board : e₁ ∈ boardEdges (n + 2) := (Finset.mem_sdiff.mp he₁).1
  induction e₁ using Sym2.ind with
  | _ u₁ u₂ =>
    have hu₁₂ : u₁ ≠ u₂ := by simpa [boardEdges] using he₁_board
    have hcardS : (Finset.univ \ ({u₁, u₂} : Finset (Fin (n + 2)))).card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hu₁₂]
      omega
    obtain ⟨f, hf⟩ := exists_emb_avoid_finset ({u₁, u₂} : Finset (Fin (n + 2))) hcardS
    obtain ⟨b₀, hb₀, hsub⟩ := aliceWins_first_move_on_sub f h hn
    have he₁_notin : s(u₁, u₂) ∉ innerEdges f := by
      intro hin
      rcases Finset.mem_image.mp hin with ⟨e₀, _, heq⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hu_mem : u₁ ∈ Sym2.map f s(a, b) := by rw [heq]; simp
        simp only [Sym2.map_mk, Sym2.mem_iff] at hu_mem
        rcases hu_mem with hfa | hfb
        · exact ((hf u₁).mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hfa.symm⟩)) (by simp)
        · exact ((hf u₁).mp (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hfb.symm⟩)) (by simp)
    have hb_not_e₁ : Sym2.map f b₀ ≠ s(u₁, u₂) := fun heq =>
      he₁_notin (heq ▸ Finset.mem_image.mpr ⟨b₀, hb₀, rfl⟩)
    have hb_free : Sym2.map f b₀ ∈ boardEdges (n + 2) \ (insert s(u₁, u₂) ∅ ∪ ∅) := by
      refine Finset.mem_sdiff.mpr ⟨innerEdges_subset_boardEdges f
        (Finset.mem_image.mpr ⟨b₀, hb₀, rfl⟩), ?_⟩
      simp [hb_not_e₁]
    have hne1 : (boardEdges (n + 2) \ (insert s(u₁, u₂) ∅ ∪ ∅)).Nonempty := ⟨_, hb_free⟩
    have hcard1 : (boardEdges (n + 2)).card - 1 = (boardEdges (n + 2)).card - 2 + 1 := by
      have hdrop := sdiff_insert_card_lt he₁
      have hpos := hne1.card_pos
      have : (boardEdges (n + 2) \ (∅ ∪ ∅)).card = (boardEdges (n + 2)).card := by simp
      omega
    rw [hcard1, firstWins_one_step_false hne1] at h2
    have h3 := h2 (Sym2.map f b₀) hb_free
    -- Define the pairing on edges between {u₁, u₂} and range f
    let swap12 : Equiv.Perm (Fin (n + 2)) := Equiv.swap u₁ u₂
    let pair : Sym2 (Fin (n + 2)) → Sym2 (Fin (n + 2)) := Sym2.map swap12
    let P : Finset (Sym2 (Fin (n + 2))) :=
      (Finset.univ.image f).biUnion fun w => {s(u₁, w), s(u₂, w)}
    have hf_ne1 : ∀ i, f i ≠ u₁ := fun i h =>
      ((hf u₁).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)) (by simp)
    have hf_ne2 : ∀ i, f i ≠ u₂ := fun i h =>
      ((hf u₂).mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)) (by simp)
    have hP_sub : P ⊆ boardEdges (n + 2) \ innerEdges f := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨w, hw, hew⟩
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hew
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rcases hew with rfl | rfl <;> simp [boardEdges, (hf_ne1 i).symm, (hf_ne2 i).symm]
      · intro hin
        rcases Finset.mem_image.mp hin with ⟨e₀, _, heq⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rcases hew with rfl | rfl
          · have : u₁ ∈ Sym2.map f s(a, b) := by rw [heq]; simp
            simp only [Sym2.map_mk, Sym2.mem_iff] at this
            rcases this with hfa | hfb
            · exact hf_ne1 a hfa.symm
            · exact hf_ne1 b hfb.symm
          · have : u₂ ∈ Sym2.map f s(a, b) := by rw [heq]; simp
            simp only [Sym2.map_mk, Sym2.mem_iff] at this
            rcases this with hfa | hfb
            · exact hf_ne2 a hfa.symm
            · exact hf_ne2 b hfb.symm
    have hpair_mem : ∀ e ∈ P, pair e ∈ P := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨w, hw, hew⟩
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hew
      refine Finset.mem_biUnion.mpr ⟨f i, hw, ?_⟩
      rcases hew with rfl | rfl
      · simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne (hf_ne1 i) (hf_ne2 i)]
      · simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne (hf_ne1 i) (hf_ne2 i)]
    have hpair_ne : ∀ e ∈ P, pair e ≠ e := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨w, hw, hew⟩
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hew
      rcases hew with rfl | rfl
      · simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne (hf_ne1 i) (hf_ne2 i),
          Sym2.eq, Sym2.rel_iff', hu₁₂.symm, (hf_ne2 i).symm]
      · simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne (hf_ne1 i) (hf_ne2 i),
          Sym2.eq, Sym2.rel_iff', hu₁₂, (hf_ne1 i).symm]
    have hpair_invol : ∀ e ∈ P, pair (pair e) = e := by
      intro e _
      induction e using Sym2.ind with
      | _ a b => simp [pair, swap12]
    have he₁_notP : s(u₁, u₂) ∉ P := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨w, hw, hew⟩
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk] at hew
      rcases hew with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
      · exact hf_ne2 i h.symm
      · exact hf_ne1 i h.symm
      · exact hf_ne2 i h.symm
      · exact hf_ne1 i h.symm
    have hpull_red : pullEdges f (insert s(u₁, u₂) ∅) = ∅ := by
      rw [pullEdges_insert_notMem f he₁_notin ∅, pullEdges_empty]
    have hpull_blue : pullEdges f (insert (Sym2.map f b₀) ∅) = {b₀} := by
      rw [pullEdges_insert_map f hb₀ ∅, pullEdges_empty]; rfl
    refine sub_board_pairing_steal f P ∅ pair hP_sub hpair_mem hpair_ne hpair_invol
      ?_ (boardEdges (n + 2) \ (insert s(u₁, u₂) ∅ ∪ insert (Sym2.map f b₀) ∅)).card rfl ?_
      (Finset.singleton_subset_iff.mpr he₁_board) (Finset.singleton_subset_iff.mpr (innerEdges_subset_boardEdges f (Finset.mem_image.mpr ⟨b₀, hb₀, rfl⟩)))
      (by simp [hb_not_e₁.symm]) (by simp) (by rw [hpull_blue, hpull_red]; exact hsub)
      (by intro x hx hxred; simp at hxred; subst hxred; exact absurd hx he₁_notP) h3
    · intro red' blue' hred' _ hdisj' _ _ hbw hP'
      have hpair_cond : ∀ w : Fin (n + 2), w ≠ u₁ → w ≠ u₂ → ¬ (s(u₁, w) ∈ red' ∧ s(u₂, w) ∈ red') := by
        intro w hw1 hw2 ⟨h1r, h2r⟩
        have hwim : w ∈ Finset.univ.image f := (hf w).mpr (by simp [hw1, hw2])
        have hmemP : s(u₁, w) ∈ P := Finset.mem_biUnion.mpr ⟨w, hwim, by simp⟩
        have hpblue := hP' s(u₁, w) hmemP h1r
        have hpeq : pair s(u₁, w) = s(u₂, w) := by
          simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne hw1 hw2]
        rw [hpeq] at hpblue
        exact Finset.disjoint_left.mp hdisj' h2r hpblue
      have hfilt : red'.filter (fun e => u₁ ∉ e ∧ u₂ ∉ e) ⊆ (pullEdges f red').image (Sym2.map f) := by
        have := filter_avoid_subset_image_pullEdges f {u₁, u₂} hf hred'
        simpa using this
      have h1 : (graphOf red').cliqueNum ≤ max ((graphOf (pullEdges f red')).cliqueNum + 1) 2 := by
        calc (graphOf red').cliqueNum
            ≤ max ((graphOf (red'.filter fun e => u₁ ∉ e ∧ u₂ ∉ e)).cliqueNum + 1) 2 :=
              cliqueNum_add_two_paired_vertices red' u₁ u₂ hpair_cond
          _ ≤ max ((graphOf ((pullEdges f red').image (Sym2.map f))).cliqueNum + 1) 2 :=
              max_le_max_right 2 (Nat.add_le_add_right (cliqueNum_mono hfilt) 1)
          _ = max ((graphOf (pullEdges f red')).cliqueNum + 1) 2 := by
              rw [cliqueNum_image_emb (by omega) f]
      have hpos : 1 ≤ (graphOf (pullEdges f red')).cliqueNum := cliqueNum_pos (by omega) _
      have h2 : (graphOf (pullEdges f blue')).cliqueNum ≤ (graphOf blue').cliqueNum :=
        cliqueNum_pullEdges_le (by omega) f blue'
      unfold aliceWin blueWinSub at *
      omega
    · have hdrop1 := sdiff_insert_card_lt he₁
      have hdrop2 := sdiff_insert_right_card_lt hb_free
      have : (boardEdges (n + 2) \ (∅ ∪ ∅)).card = (boardEdges (n + 2)).card := by simp
      omega

theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2) :=
  ⟨not_aliceWins_add_one hn h, not_aliceWins_add_two hn h⟩

/-! ## Proof of `clique_add_three` (`k = 3`, `n ≥ 25`) -/

/-- Helper: given `u, v₁, v₂` distinct, `f` avoiding `{u, v₁, v₂}`, `s(u, v₁), s(u, v₂) ∈ blue`,
    and at most 2 "bad" vertices in `range f` already touched by `red`, Blue wins by pairing
    all remaining `w ∈ range f`. -/
private theorem steal_three_after_blue_star {n : ℕ} (hn : 25 ≤ n)
    (f : Fin n ↪ Fin (n + 3))
    {u v₁ v₂ : Fin (n + 3)} (huv₁ : u ≠ v₁) (huv₂ : u ≠ v₂) (hv₁₂ : v₁ ≠ v₂)
    (hf : ∀ x : Fin (n + 3), x ∈ Finset.univ.image f ↔ x ∉ ({u, v₁, v₂} : Finset (Fin (n + 3))))
    (bad : Finset (Fin (n + 3))) (hbad_card : bad.card ≤ 2)
    {fuel : ℕ} {red blue : Finset (Sym2 (Fin (n + 3)))}
    (hfuel : (boardEdges (n + 3) \ (red ∪ blue)).card ≤ fuel)
    (hred : red ⊆ boardEdges (n + 3)) (hblue : blue ⊆ boardEdges (n + 3)) (hdisj : Disjoint red blue)
    (hbu₁ : s(u, v₁) ∈ blue) (hbu₂ : s(u, v₂) ∈ blue)
    (hred_clean : ∀ w ∈ Finset.univ.image f, w ∉ bad → s(v₁, w) ∉ red ∧ s(v₂, w) ∉ red)
    (hsub : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
      (pullEdges f blue) (pullEdges f red)) :
    ¬ FirstWins (n + 3) 1 1 (aliceWin (n + 3)) fuel true red blue := by
  let swap12 : Equiv.Perm (Fin (n + 3)) := Equiv.swap v₁ v₂
  let pair : Sym2 (Fin (n + 3)) → Sym2 (Fin (n + 3)) := Sym2.map swap12
  let good : Finset (Fin (n + 3)) := (Finset.univ.image f) \ bad
  let P : Finset (Sym2 (Fin (n + 3))) := good.biUnion fun w => {s(v₁, w), s(v₂, w)}
  have hf_ne : ∀ w ∈ Finset.univ.image f, w ≠ u ∧ w ≠ v₁ ∧ w ≠ v₂ := by
    intro w hw
    have := (hf w).mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hP_sub : P ⊆ boardEdges (n + 3) \ innerEdges f := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨w, hw, hew⟩
    have hwim : w ∈ Finset.univ.image f := (Finset.mem_sdiff.mp hw).1
    obtain ⟨_, hw1, hw2⟩ := hf_ne w hwim
    simp only [Finset.mem_insert, Finset.mem_singleton] at hew
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rcases hew with rfl | rfl <;> simp [boardEdges, hw1.symm, hw2.symm]
    · intro hin
      rcases Finset.mem_image.mp hin with ⟨e₀, _, heq⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        rcases hew with rfl | rfl
        · have : v₁ ∈ Sym2.map f s(a, b) := by rw [heq]; simp
          simp only [Sym2.map_mk, Sym2.mem_iff] at this
          rcases this with hfa | hfb
          · exact (hf_ne (f a) (Finset.mem_image_of_mem f (Finset.mem_univ a))).2.1 hfa.symm
          · exact (hf_ne (f b) (Finset.mem_image_of_mem f (Finset.mem_univ b))).2.1 hfb.symm
        · have : v₂ ∈ Sym2.map f s(a, b) := by rw [heq]; simp
          simp only [Sym2.map_mk, Sym2.mem_iff] at this
          rcases this with hfa | hfb
          · exact (hf_ne (f a) (Finset.mem_image_of_mem f (Finset.mem_univ a))).2.2 hfa.symm
          · exact (hf_ne (f b) (Finset.mem_image_of_mem f (Finset.mem_univ b))).2.2 hfb.symm
  have hpair_mem : ∀ e ∈ P, pair e ∈ P := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨w, hw, hew⟩
    obtain ⟨_, hw1, hw2⟩ := hf_ne w (Finset.mem_sdiff.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hew
    refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
    rcases hew with rfl | rfl
    · simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne hw1 hw2]
    · simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne hw1 hw2]
  have hpair_ne : ∀ e ∈ P, pair e ≠ e := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨w, hw, hew⟩
    obtain ⟨_, hw1, hw2⟩ := hf_ne w (Finset.mem_sdiff.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hew
    rcases hew with rfl | rfl
    · simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne hw1 hw2,
        Sym2.eq, Sym2.rel_iff', hv₁₂.symm, hw2.symm]
    · simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne hw1 hw2,
        Sym2.eq, Sym2.rel_iff', hv₁₂, hw1.symm]
  have hpair_invol : ∀ e ∈ P, pair (pair e) = e := by
    intro e _
    induction e using Sym2.ind with
    | _ a b => simp [pair, swap12]
  have hPinv : ∀ e ∈ P, e ∈ red → pair e ∈ blue := by
    intro e he hered
    rcases Finset.mem_biUnion.mp he with ⟨w, hw, hew⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwim, hwnbad⟩
    have hcl := hred_clean w hwim hwnbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hew
    rcases hew with rfl | rfl
    · exact absurd hered hcl.1
    · exact absurd hered hcl.2
  refine sub_board_pairing_steal f P {s(u, v₁), s(u, v₂)} pair hP_sub hpair_mem hpair_ne hpair_invol
    ?_ (boardEdges (n + 3) \ (red ∪ blue)).card rfl hfuel hred hblue hdisj
    (by simp [Finset.insert_subset_iff, hbu₁, hbu₂]) hsub hPinv
  intro red' blue' hred' _ hdisj' hB₀' hfull' hbw hP'
  have huv₁_notred : s(u, v₁) ∉ red' :=
    fun hr => Finset.disjoint_left.mp hdisj' hr (hB₀' (by simp))
  have huv₂_notred : s(u, v₂) ∉ red' :=
    fun hr => Finset.disjoint_left.mp hdisj' hr (hB₀' (by simp))
  have hcommon_sub : (Finset.univ.filter fun w : Fin (n + 3) =>
      w ≠ u ∧ w ≠ v₁ ∧ w ≠ v₂ ∧ s(v₁, w) ∈ red' ∧ s(v₂, w) ∈ red') ⊆ bad := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hwu, hw1, hw2, hr1, hr2⟩ := hw
    by_contra hwnbad
    have hwim : w ∈ Finset.univ.image f := (hf w).mpr (by simp [hwu, hw1, hw2])
    have hwgood : w ∈ good := Finset.mem_sdiff.mpr ⟨hwim, hwnbad⟩
    have hmemP : s(v₁, w) ∈ P := Finset.mem_biUnion.mpr ⟨w, hwgood, by simp⟩
    have hpblue := hP' s(v₁, w) hmemP hr1
    have hpeq : pair s(v₁, w) = s(v₂, w) := by
      simp [pair, swap12, Equiv.swap_apply_of_ne_of_ne hw1 hw2]
    rw [hpeq] at hpblue
    exact Finset.disjoint_left.mp hdisj' hr2 hpblue
  have hcommon : (Finset.univ.filter fun w : Fin (n + 3) =>
      w ≠ u ∧ w ≠ v₁ ∧ w ≠ v₂ ∧ s(v₁, w) ∈ red' ∧ s(v₂, w) ∈ red').card ≤ 2 :=
    (Finset.card_le_card hcommon_sub).trans hbad_card
  have hfilt : red'.filter (fun e => u ∉ e ∧ v₁ ∉ e ∧ v₂ ∉ e) ⊆
      (pullEdges f red').image (Sym2.map f) := by
    have := filter_avoid_subset_image_pullEdges f {u, v₁, v₂} hf hred'
    simpa [and_assoc] using this
  have h1 : (graphOf red').cliqueNum ≤ max ((graphOf (pullEdges f red')).cliqueNum + 1) 4 := by
    calc (graphOf red').cliqueNum
        ≤ max ((graphOf (red'.filter fun e => u ∉ e ∧ v₁ ∉ e ∧ v₂ ∉ e)).cliqueNum + 1) 4 :=
          cliqueNum_add_three_vertices red' u v₁ v₂ huv₁_notred huv₂_notred hcommon
      _ ≤ max ((graphOf ((pullEdges f red').image (Sym2.map f))).cliqueNum + 1) 4 :=
          max_le_max_right 4 (Nat.add_le_add_right (cliqueNum_mono hfilt) 1)
      _ = max ((graphOf (pullEdges f red')).cliqueNum + 1) 4 := by
          rw [cliqueNum_image_emb (by omega) f]
  have hram : 3 ≤ (graphOf (pullEdges f red')).cliqueNum ∨
      4 ≤ (graphOf (pullEdges f blue')).cliqueNum := by
    have hcov := pullEdges_cover f hfull'
    rw [Finset.union_comm] at hcov
    exact ramsey_3_4 (by omega) (pullEdges f red') (pullEdges f blue') hcov
  have h2 : (graphOf (pullEdges f blue')).cliqueNum ≤ (graphOf blue').cliqueNum :=
    cliqueNum_pullEdges_le (by omega) f blue'
  unfold aliceWin blueWinSub at *
  omega

/-- A single edge `a` can match `s(v₁, w)` or `s(v₂, w)` for at most 1 vertex `w ∉ {v₁, v₂}`. -/
private lemma card_touch_edge_le_one {m : ℕ} (v₁ v₂ : Fin m) (hv : v₁ ≠ v₂) (a : Sym2 (Fin m)) :
    (Finset.univ.filter fun w : Fin m =>
      w ≠ v₁ ∧ w ≠ v₂ ∧ (s(v₁, w) = a ∨ s(v₂, w) = a)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro w₁ hw₁ w₂ hw₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
  obtain ⟨hw1_1, hw1_2, h1⟩ := hw₁
  obtain ⟨hw2_1, hw2_2, h2⟩ := hw₂
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have heq : s(v₁, w₁) = s(v₁, w₂) := h1.trans h2.symm
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h.symm hw2_1
  · have heq : s(v₁, w₁) = s(v₂, w₂) := h1.trans h2.symm
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h hv
    · exact absurd h hw1_2
  · have heq : s(v₂, w₁) = s(v₁, w₂) := h1.trans h2.symm
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h.symm hv
    · exact absurd h hw1_1
  · have heq : s(v₂, w₁) = s(v₂, w₂) := h1.trans h2.symm
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h.symm hw2_2

private lemma sym2_not_innerEdges_of_mem {n m : ℕ} (f : Fin n ↪ Fin m)
    {S : Finset (Fin m)} (hf : ∀ x : Fin m, x ∈ Finset.univ.image f ↔ x ∉ S)
    {v : Fin m} (hv : v ∈ S) {e : Sym2 (Fin m)} (hve : v ∈ e) :
    e ∉ innerEdges f := by
  intro hin
  rcases Finset.mem_image.mp hin with ⟨e₀, _, rfl⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact ((hf (f a)).mp (Finset.mem_image_of_mem f (Finset.mem_univ a))) hv
    · exact ((hf (f b)).mp (Finset.mem_image_of_mem f (Finset.mem_univ b))) hv

/-- Main `k = 3` loop: Alice and Bob play inside `E_in` until Alice plays outside `E_in` (or `E_in` fills). -/
private theorem play_until_outside {n : ℕ} (hn : 25 ≤ n)
    (f : Fin n ↪ Fin (n + 3))
    {x y z : Fin (n + 3)} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hf : ∀ w : Fin (n + 3), w ∈ Finset.univ.image f ↔ w ∉ ({x, y, z} : Finset (Fin (n + 3))))
    (e₁ e₂ : Sym2 (Fin (n + 3))) (he₁y : y ∉ e₁) (he₁z : z ∉ e₁) :
    ∀ k : ℕ, ∀ {fuel : ℕ} {red blue : Finset (Sym2 (Fin (n + 3)))},
      (boardEdges (n + 3) \ (red ∪ blue)).card = k →
      k ≤ fuel →
      red ⊆ boardEdges (n + 3) → blue ⊆ boardEdges (n + 3) → Disjoint red blue →
      s(x, y) ∈ blue → s(x, z) ∉ red ∪ blue → s(y, z) ∉ red ∪ blue →
      (∀ e ∈ red, e ∉ innerEdges f → e = e₁ ∨ e = e₂) →
      FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
        (pullEdges f blue) (pullEdges f red) →
      ¬ FirstWins (n + 3) 1 1 (aliceWin (n + 3)) fuel true red blue := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro fuel red blue hk hfuel hred hblue hdisj hbxy hnxz hnyz hred_out hsub hwin
    have hxz_board : s(x, z) ∈ boardEdges (n + 3) := by simp [boardEdges, hxz]
    have hyz_board : s(y, z) ∈ boardEdges (n + 3) := by simp [boardEdges, hyz]
    have hxz_free : s(x, z) ∈ boardEdges (n + 3) \ (red ∪ blue) :=
      Finset.mem_sdiff.mpr ⟨hxz_board, hnxz⟩
    have hyz_free : s(y, z) ∈ boardEdges (n + 3) \ (red ∪ blue) :=
      Finset.mem_sdiff.mpr ⟨hyz_board, hnyz⟩
    have hxz_ne_yz : s(x, z) ≠ s(y, z) := by
      simp [Sym2.eq, Sym2.rel_iff', hxy, hyz.symm]
    have hne : (boardEdges (n + 3) \ (red ∪ blue)).Nonempty := ⟨s(x, z), hxz_free⟩
    cases fuel with
    | zero => have := hne.card_pos; omega
    | succ fuel' =>
      rw [firstWins_one_step_true hne] at hwin
      rcases hwin with ⟨e, he, hwin'⟩
      have he_board : e ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp he).1
      have he_not_rb : e ∉ red ∪ blue := (Finset.mem_sdiff.mp he).2
      have he_not_red : e ∉ red := fun h => he_not_rb (Finset.mem_union_left _ h)
      have he_not_blue : e ∉ blue := fun h => he_not_rb (Finset.mem_union_right _ h)
      have hred' : insert e red ⊆ boardEdges (n + 3) := Finset.insert_subset he_board hred
      have hdisj' : Disjoint (insert e red) blue :=
        Finset.disjoint_insert_left.mpr ⟨he_not_blue, hdisj⟩
      have hcard1 : (boardEdges (n + 3) \ (insert e red ∪ blue)).card = k - 1 := by
        rw [sdiff_insert_card_lt he, hk]
      have hne' : (boardEdges (n + 3) \ (insert e red ∪ blue)).Nonempty := by
        by_cases h : e = s(x, z)
        · refine ⟨s(y, z), Finset.mem_sdiff.mpr ⟨hyz_board, ?_⟩⟩
          subst h
          simp [hxz_ne_yz.symm, Finset.mem_union, hnyz]
        · refine ⟨s(x, z), Finset.mem_sdiff.mpr ⟨hxz_board, ?_⟩⟩
          simp [Ne.symm h, Finset.mem_union, hnxz]
      cases fuel' with
      | zero => have := hne'.card_pos; omega
      | succ fuel'' =>
        rw [firstWins_one_step_false hne'] at hwin'
        have hxz_notin : s(x, z) ∉ innerEdges f :=
          sym2_not_innerEdges_of_mem f hf (v := z) (by simp) (by simp)
        have hyz_notin : s(y, z) ∉ innerEdges f :=
          sym2_not_innerEdges_of_mem f hf (v := z) (by simp) (by simp)
        by_cases hein : e ∈ innerEdges f
        · -- Alice plays inside E_in
          have he_ne_xz : e ≠ s(x, z) := fun h => hxz_notin (h ▸ hein)
          have he_ne_yz : e ≠ s(y, z) := fun h => hyz_notin (h ▸ hein)
          rcases Finset.mem_image.mp hein with ⟨e₀, he₀, rfl⟩
          have he₀_free : e₀ ∈ boardEdges n \ (pullEdges f blue ∪ pullEdges f red) := by
            simp only [Finset.mem_sdiff, Finset.mem_union, mem_pullEdges]
            refine ⟨he₀, ?_⟩
            rintro (⟨_, hb⟩ | ⟨_, hr⟩)
            · exact he_not_blue hb
            · exact he_not_red hr
          have hne_sub : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).Nonempty :=
            ⟨e₀, he₀_free⟩
          obtain ⟨fsub, hfsub⟩ : ∃ fsub, (boardEdges n).card = fsub + 1 := by
            have h1 := hne_sub.card_pos; have h2 : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).card ≤ (boardEdges n).card := Finset.card_le_card Finset.sdiff_subset; exact ⟨(boardEdges n).card - 1, by omega⟩
          rw [hfsub, firstWins_one_step_false hne_sub] at hsub
          have hsub1 := hsub e₀ he₀_free
          rw [← pullEdges_insert_map f he₀ red] at hsub1
          by_cases hsub_free :
              boardEdges n \ (pullEdges f blue ∪ pullEdges f (insert (Sym2.map f e₀) red)) = ∅
          · -- Sub-board is now FULL! Bob claims s(x, z) and switches to steal_three_after_blue_star
            have hxz_free' : s(x, z) ∈ boardEdges (n + 3) \ (insert (Sym2.map f e₀) red ∪ blue) := by
              refine Finset.mem_sdiff.mpr ⟨hxz_board, ?_⟩
              simp [he_ne_xz.symm, hnxz]
            have hsub'' : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
                (pullEdges f (insert s(x, z) blue))
                (pullEdges f (insert (Sym2.map f e₀) red)) := by
              rw [pullEdges_insert_notMem f hxz_notin blue, firstWins_of_free_empty hsub_free]
              exact (firstWins_of_free_empty hsub_free).mp hsub1
            let bad : Finset (Fin (n + 3)) := Finset.univ.filter fun w =>
              w ≠ y ∧ w ≠ z ∧ (s(y, w) = e₂ ∨ s(z, w) = e₂)
            have hbad_card : bad.card ≤ 2 :=
              (card_touch_edge_le_one y z hyz e₂).trans (by omega)
            have hcard2 : (boardEdges (n + 3) \ (insert (Sym2.map f e₀) red ∪ insert s(x, z) blue)).card ≤
                fuel'' := by
              have hd := sdiff_insert_right_card_lt hxz_free'
              omega
            refine steal_three_after_blue_star hn f hxy hxz hyz hf bad hbad_card hcard2
              hred' (Finset.insert_subset hxz_board hblue)
              (Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp hxz_free').2
                (Finset.mem_union_left _ h), hdisj'⟩)
              (Finset.mem_insert_of_mem hbxy) (Finset.mem_insert_self _ _) ?_ hsub''
              (hwin' s(x, z) hxz_free')
            intro w hwim hwnbad
            have hwne := (hf w).mp hwim
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwne
            obtain ⟨_, hwy, hwz⟩ := hwne
            constructor
            · intro hmem
              have hnot_in : s(y, w) ∉ innerEdges f :=
                sym2_not_innerEdges_of_mem f hf (v := y) (by simp) (by simp)
              rcases Finset.mem_insert.mp hmem with heq | hr
              · exact hnot_in (heq ▸ hein)
              · rcases hred_out _ hr hnot_in with h1 | h2
                · exact he₁y (h1 ▸ by simp)
                · exact hwnbad (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwy, hwz, Or.inl h2⟩)
            · intro hmem
              have hnot_in : s(z, w) ∉ innerEdges f :=
                sym2_not_innerEdges_of_mem f hf (v := z) (by simp) (by simp)
              rcases Finset.mem_insert.mp hmem with heq | hr
              · exact hnot_in (heq ▸ hein)
              · rcases hred_out _ hr hnot_in with h1 | h2
                · exact he₁z (h1 ▸ by simp)
                · exact hwnbad (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwy, hwz, Or.inr h2⟩)
          · -- Sub-board still has a free edge: Bob plays his winning response b₀ ∈ E_in and recurses!
            have hne_sub' :
                (boardEdges n \ (pullEdges f blue ∪
                  pullEdges f (insert (Sym2.map f e₀) red))).Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr hsub_free
            have hcard_sub' :
                (boardEdges n \ (pullEdges f blue ∪
                  pullEdges f (insert (Sym2.map f e₀) red))).card ≤ fsub := by
              have h1 : (boardEdges n \ (pullEdges f blue ∪ pullEdges f red)).card ≤
                  (boardEdges n).card := Finset.card_le_card Finset.sdiff_subset
              have h2 := sdiff_insert_right_card_lt he₀_free
              rw [← pullEdges_insert_map f he₀ red] at h2
              have := hne_sub.card_pos
              omega
            cases fsub with
            | zero => have := hne_sub'.card_pos; omega
            | succ fsub' =>
              rw [firstWins_one_step_true hne_sub'] at hsub1
              rcases hsub1 with ⟨b₀, hb₀, hsub2⟩
              have hb₀_board : b₀ ∈ boardEdges n := (Finset.mem_sdiff.mp hb₀).1
              have hb₀_not : b₀ ∉ pullEdges f blue ∪ pullEdges f (insert (Sym2.map f e₀) red) :=
                (Finset.mem_sdiff.mp hb₀).2
              have hb_in : Sym2.map f b₀ ∈ innerEdges f :=
                Finset.mem_image.mpr ⟨b₀, hb₀_board, rfl⟩
              have hb_free : Sym2.map f b₀ ∈ boardEdges (n + 3) \ (insert (Sym2.map f e₀) red ∪ blue) := by
                refine Finset.mem_sdiff.mpr ⟨innerEdges_subset_boardEdges f hb_in, ?_⟩
                intro hmem
                rcases Finset.mem_union.mp hmem with hr | hb
                · exact hb₀_not (Finset.mem_union_right _ ((mem_pullEdges f).mpr ⟨hb₀_board, hr⟩))
                · exact hb₀_not (Finset.mem_union_left _ ((mem_pullEdges f).mpr ⟨hb₀_board, hb⟩))
              rw [← pullEdges_insert_map f hb₀_board blue] at hsub2
              have hsub'' : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
                  (pullEdges f (insert (Sym2.map f b₀) blue))
                  (pullEdges f (insert (Sym2.map f e₀) red)) := by
                have hle1 : (boardEdges n \ (pullEdges f (insert (Sym2.map f b₀) blue) ∪
                    pullEdges f (insert (Sym2.map f e₀) red))).card ≤ fsub' := by
                  have hdrop := sdiff_insert_card_lt hb₀
                  rw [← pullEdges_insert_map f hb₀_board blue] at hdrop
                  have := hne_sub'.card_pos
                  omega
                have hle2 : (boardEdges n \ (pullEdges f (insert (Sym2.map f b₀) blue) ∪
                    pullEdges f (insert (Sym2.map f e₀) red))).card ≤ (boardEdges n).card :=
                  Finset.card_le_card Finset.sdiff_subset
                exact (firstWins_fuel_eq hle1 hle2).mp hsub2
              have hcard2 : (boardEdges (n + 3) \ (insert (Sym2.map f e₀) red ∪
                  insert (Sym2.map f b₀) blue)).card = k - 2 := by
                rw [sdiff_insert_right_card_lt hb_free, hcard1]; omega
              have hlt : k - 2 < k := by have := hne.card_pos; omega
              have hb_ne_xz : Sym2.map f b₀ ≠ s(x, z) := fun h => hxz_notin (h ▸ hb_in)
              have hb_ne_yz : Sym2.map f b₀ ≠ s(y, z) := fun h => hyz_notin (h ▸ hb_in)
              exact ih (k - 2) hlt hcard2 (by omega) hred'
                (Finset.insert_subset (innerEdges_subset_boardEdges f hb_in) hblue)
                (Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp hb_free).2
                  (Finset.mem_union_left _ h), hdisj'⟩)
                (Finset.mem_insert_of_mem hbxy)
                (by simp [he_ne_xz.symm, hb_ne_xz.symm, hnxz])
                (by simp [he_ne_yz.symm, hb_ne_yz.symm, hnyz])
                (fun e' he' hnot => by
                  rcases Finset.mem_insert.mp he' with rfl | hr
                  · exact absurd hein hnot
                  · exact hred_out e' hr hnot)
                hsub'' (hwin' (Sym2.map f b₀) hb_free)
        · -- Alice plays e ∉ innerEdges f!
          have hpull_red : pullEdges f (insert e red) = pullEdges f red :=
            pullEdges_insert_notMem f hein red
          by_cases hexz : e = s(x, z)
          · -- Subcase e = s(x, z): Bob claims s(y, z), sets u := y, v₁ := x, v₂ := z!
            have hyz_free' : s(y, z) ∈ boardEdges (n + 3) \ (insert e red ∪ blue) := by
              refine Finset.mem_sdiff.mpr ⟨hyz_board, ?_⟩
              subst hexz
              simp [hxz_ne_yz.symm, hnyz]
            have hsub'' : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
                (pullEdges f (insert s(y, z) blue)) (pullEdges f (insert e red)) := by
              rw [pullEdges_insert_notMem f hyz_notin blue, hpull_red]
              exact hsub
            let S1 : Finset (Fin (n + 3)) := Finset.univ.filter fun w =>
              w ≠ x ∧ w ≠ z ∧ (s(x, w) = e₁ ∨ s(z, w) = e₁)
            let S2 : Finset (Fin (n + 3)) := Finset.univ.filter fun w =>
              w ≠ x ∧ w ≠ z ∧ (s(x, w) = e₂ ∨ s(z, w) = e₂)
            let bad : Finset (Fin (n + 3)) := S1 ∪ S2
            have hbad_card : bad.card ≤ 2 := calc
              (S1 ∪ S2).card ≤ S1.card + S2.card := Finset.card_union_le _ _
              _ ≤ 1 + 1 := Nat.add_le_add (card_touch_edge_le_one x z hxz e₁)
                  (card_touch_edge_le_one x z hxz e₂)
              _ = 2 := rfl
            have hcard2 : (boardEdges (n + 3) \ (insert e red ∪ insert s(y, z) blue)).card ≤
                fuel'' := by
              have hd := sdiff_insert_right_card_lt hyz_free'
              omega
            have hf' : ∀ w : Fin (n + 3), w ∈ Finset.univ.image f ↔
                w ∉ ({y, x, z} : Finset (Fin (n + 3))) := by
              intro w; rw [hf w]; simp [or_comm, or_left_comm]
            have hbyx : s(y, x) ∈ insert s(y, z) blue := Finset.mem_insert_of_mem (by rwa [Sym2.eq_swap])
            refine steal_three_after_blue_star hn f hxy.symm hyz hxz hf' bad hbad_card hcard2
              hred' (Finset.insert_subset hyz_board hblue)
              (Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp hyz_free').2
                (Finset.mem_union_left _ h), hdisj'⟩)
              hbyx (Finset.mem_insert_self _ _) ?_ hsub'' (hwin' s(y, z) hyz_free')
            intro w hwim hwnbad
            have hwne := (hf w).mp hwim
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwne
            obtain ⟨hwx, hwy, hwz⟩ := hwne
            constructor
            · intro hmem
              rcases Finset.mem_insert.mp hmem with heq | hr
              · rw [hexz] at heq
                simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨_, h⟩ | ⟨h, _⟩
                · exact hwz h
                · exact hxz h
              · have hnot_in : s(x, w) ∉ innerEdges f :=
                  sym2_not_innerEdges_of_mem f hf (v := x) (by simp) (by simp)
                rcases hred_out _ hr hnot_in with h1 | h2
                · exact hwnbad (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hwz, Or.inl h1⟩))
                · exact hwnbad (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hwz, Or.inl h2⟩))
            · intro hmem
              rcases Finset.mem_insert.mp hmem with heq | hr
              · rw [hexz] at heq
                simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨h, _⟩ | ⟨_, h⟩
                · exact hxz h.symm
                · exact hwx h
              · have hnot_in : s(z, w) ∉ innerEdges f :=
                  sym2_not_innerEdges_of_mem f hf (v := z) (by simp) (by simp)
                rcases hred_out _ hr hnot_in with h1 | h2
                · exact hwnbad (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hwz, Or.inr h1⟩))
                · exact hwnbad (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hwz, Or.inr h2⟩))
          · -- Subcase e ≠ s(x, z): Bob claims s(x, z), sets u := x, v₁ := y, v₂ := z!
            have hxz_free' : s(x, z) ∈ boardEdges (n + 3) \ (insert e red ∪ blue) := by
              refine Finset.mem_sdiff.mpr ⟨hxz_board, ?_⟩
              simp [Ne.symm hexz, hnxz]
            have hsub'' : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
                (pullEdges f (insert s(x, z) blue)) (pullEdges f (insert e red)) := by
              rw [pullEdges_insert_notMem f hxz_notin blue, hpull_red]
              exact hsub
            let S1 : Finset (Fin (n + 3)) := Finset.univ.filter fun w =>
              w ≠ y ∧ w ≠ z ∧ (s(y, w) = e₂ ∨ s(z, w) = e₂)
            let S2 : Finset (Fin (n + 3)) := Finset.univ.filter fun w =>
              w ≠ y ∧ w ≠ z ∧ (s(y, w) = e ∨ s(z, w) = e)
            let bad : Finset (Fin (n + 3)) := S1 ∪ S2
            have hbad_card : bad.card ≤ 2 := calc
              (S1 ∪ S2).card ≤ S1.card + S2.card := Finset.card_union_le _ _
              _ ≤ 1 + 1 := Nat.add_le_add (card_touch_edge_le_one y z hyz e₂)
                  (card_touch_edge_le_one y z hyz e)
              _ = 2 := rfl
            have hcard2 : (boardEdges (n + 3) \ (insert e red ∪ insert s(x, z) blue)).card ≤
                fuel'' := by
              have hd := sdiff_insert_right_card_lt hxz_free'
              omega
            refine steal_three_after_blue_star hn f hxy hxz hyz hf bad hbad_card hcard2
              hred' (Finset.insert_subset hxz_board hblue)
              (Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_sdiff.mp hxz_free').2
                (Finset.mem_union_left _ h), hdisj'⟩)
              (Finset.mem_insert_of_mem hbxy) (Finset.mem_insert_self _ _) ?_ hsub''
              (hwin' s(x, z) hxz_free')
            intro w hwim hwnbad
            have hwne := (hf w).mp hwim
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwne
            obtain ⟨_, hwy, hwz⟩ := hwne
            constructor
            · intro hmem
              rcases Finset.mem_insert.mp hmem with heq | hr
              · exact hwnbad (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwy, hwz, Or.inl heq⟩))
              · have hnot_in : s(y, w) ∉ innerEdges f :=
                  sym2_not_innerEdges_of_mem f hf (v := y) (by simp) (by simp)
                rcases hred_out _ hr hnot_in with h1 | h2
                · exact he₁y (h1 ▸ by simp)
                · exact hwnbad (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwy, hwz, Or.inl h2⟩))
            · intro hmem
              rcases Finset.mem_insert.mp hmem with heq | hr
              · exact hwnbad (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwy, hwz, Or.inr heq⟩))
              · have hnot_in : s(z, w) ∉ innerEdges f :=
                  sym2_not_innerEdges_of_mem f hf (v := z) (by simp) (by simp)
                rcases hred_out _ hr hnot_in with h1 | h2
                · exact he₁z (h1 ▸ by simp)
                · exact hwnbad (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwy, hwz, Or.inr h2⟩))

theorem erdos_778.variants.clique_add_three {n : ℕ} (hn : 25 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) := by
  intro hwin0
  have hne0 : (boardEdges (n + 3) \ (∅ ∪ ∅)).Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [boardEdges]
  have hcard0 : (boardEdges (n + 3)).card = (boardEdges (n + 3)).card - 1 + 1 := by
    have : 0 < (boardEdges (n + 3)).card := by simpa using hne0.card_pos
    omega
  unfold AliceWinsClique BiasedFirstWins at hwin0
  rw [hcard0, firstWins_one_step_true hne0] at hwin0
  rcases hwin0 with ⟨e₁, he₁, hwin1⟩
  have he₁_board : e₁ ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp he₁).1
  induction e₁ using Sym2.ind with
  | _ x b =>
    have hxb : x ≠ b := by simpa [boardEdges] using he₁_board
    -- Step 1: Bob picks y ∉ {x, b} and claims s(x, y)
    have hex_y : (Finset.univ \ ({x, b} : Finset (Fin (n + 3)))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := congrArg Finset.card hemp
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hxb, Finset.card_empty] at hcard
      omega
    obtain ⟨y, hy⟩ := hex_y
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hy
    obtain ⟨hyx, hyb⟩ := hy
    have hxy_board : s(x, y) ∈ boardEdges (n + 3) := by simp [boardEdges, Ne.symm hyx]
    have hxy_ne_e₁ : s(x, y) ≠ s(x, b) := by
      simp [Sym2.eq, Sym2.rel_iff', hyb, hxb]
    have hxy_free : s(x, y) ∈ boardEdges (n + 3) \ (insert s(x, b) ∅ ∪ ∅) := by
      refine Finset.mem_sdiff.mpr ⟨hxy_board, ?_⟩
      simp [hxy_ne_e₁]
    have hne1 : (boardEdges (n + 3) \ (insert s(x, b) ∅ ∪ ∅)).Nonempty := ⟨_, hxy_free⟩
    have hcard1 : (boardEdges (n + 3)).card - 1 = (boardEdges (n + 3)).card - 2 + 1 := by
      have hd := sdiff_insert_card_lt he₁
      have hpos := hne1.card_pos
      have : (boardEdges (n + 3) \ (∅ ∪ ∅)).card = (boardEdges (n + 3)).card := by simp
      omega
    rw [hcard1, firstWins_one_step_false hne1] at hwin1
    have hwin2 := hwin1 s(x, y) hxy_free
    -- Step 2: Alice plays e₂
    have hex_w : (Finset.univ \ ({x, y, b} : Finset (Fin (n + 3)))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := congrArg Finset.card hemp
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_empty] at hcard
      have h3 : ({x, y, b} : Finset (Fin (n + 3))).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      omega
    obtain ⟨w₀, hw₀⟩ := hex_w
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hw₀
    have hne2 : (boardEdges (n + 3) \ (insert s(x, b) ∅ ∪ insert s(x, y) ∅)).Nonempty := by
      refine ⟨s(x, w₀), Finset.mem_sdiff.mpr ⟨by simp [boardEdges, Ne.symm hw₀.1], ?_⟩⟩
      simp [Sym2.eq, Sym2.rel_iff', hw₀.1, hw₀.2.1, hw₀.2.2]
    have hcard2 : (boardEdges (n + 3)).card - 2 = (boardEdges (n + 3)).card - 3 + 1 := by
      have hd1 := sdiff_insert_card_lt he₁
      have hd2 := sdiff_insert_right_card_lt hxy_free
      have hpos := hne2.card_pos
      have : (boardEdges (n + 3) \ (∅ ∪ ∅)).card = (boardEdges (n + 3)).card := by simp
      omega
    rw [hcard2, firstWins_one_step_true hne2] at hwin2
    rcases hwin2 with ⟨e₂, he₂, hwin3⟩
    have he₂_board : e₂ ∈ boardEdges (n + 3) := (Finset.mem_sdiff.mp he₂).1
    have he₂_not : e₂ ∉ (insert s(x, b) ∅ ∪ insert s(x, y) ∅ : Finset (Sym2 (Fin (n + 3)))) := (Finset.mem_sdiff.mp he₂).2
    -- Step 3: Pick z ∉ {x, y, b} such that e₂ is incident to {x, y, z} and s(x, z) ≠ e₂, s(y, z) ≠ e₂!
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hcd : c ≠ d := by simpa [boardEdges] using he₂_board
      obtain ⟨z, hzx, hzy, hzb, he₂_inc, hxz_ne_e₂, hyz_ne_e₂⟩ :
          ∃ z : Fin (n + 3), z ≠ x ∧ z ≠ y ∧ z ≠ b ∧
            (x ∈ s(c, d) ∨ y ∈ s(c, d) ∨ z ∈ s(c, d)) ∧
            s(x, z) ≠ s(c, d) ∧ s(y, z) ≠ s(c, d) := by
        by_cases hinc : x ∈ s(c, d) ∨ y ∈ s(c, d)
        · -- Pick any z ∉ {x, y, b, c, d}
          have hex_z : (Finset.univ \ ({x, y, b, c, d} : Finset (Fin (n + 3)))).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hcard := congrArg Finset.card hemp
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_empty] at hcard
            have h5 : ({x, y, b, c, d} : Finset (Fin (n + 3))).card ≤ 5 := by
              calc ({x, y, b, c, d} : Finset (Fin (n + 3))).card
                  ≤ ({y, b, c, d} : Finset (Fin (n + 3))).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({b, c, d} : Finset (Fin (n + 3))).card + 1 + 1 :=
                    Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ ≤ ({c, d} : Finset (Fin (n + 3))).card + 1 + 1 + 1 :=
                    Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                _ ≤ 2 + 1 + 1 + 1 := by
                    have := Finset.card_le_two (a := c) (b := d); omega
            omega
          obtain ⟨z, hz⟩ := hex_z
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hz
          obtain ⟨hzx, hzy, hzb, hzc, hzd⟩ := hz
          refine ⟨z, hzx, hzy, hzb, Or.elim hinc Or.inl (fun h => Or.inr (Or.inl h)), ?_, ?_⟩
          · intro heq; have : z ∈ s(c, d) := by rw [← heq]; simp
            simp only [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> contradiction
          · intro heq; have : z ∈ s(c, d) := by rw [← heq]; simp
            simp only [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> contradiction
        · -- Neither x nor y is in s(c, d): pick z = c if c ≠ b else z = d
          push Not at hinc
          obtain ⟨hx_not, hy_not⟩ := hinc
          simp only [Sym2.mem_iff, not_or] at hx_not hy_not
          by_cases hcb : c = b
          · refine ⟨d, Ne.symm hx_not.2, Ne.symm hy_not.2, by rw [← hcb]; exact hcd.symm,
              Or.inr (Or.inr (by simp)), ?_, ?_⟩
            · intro heq; have : x ∈ s(c, d) := by rw [← heq]; simp
              simp only [Sym2.mem_iff] at this; rcases this with h | h
              · exact hx_not.1 h
              · exact hx_not.2 h
            · intro heq; have : y ∈ s(c, d) := by rw [← heq]; simp
              simp only [Sym2.mem_iff] at this; rcases this with h | h
              · exact hy_not.1 h
              · exact hy_not.2 h
          · refine ⟨c, Ne.symm hx_not.1, Ne.symm hy_not.1, hcb,
              Or.inr (Or.inr (by simp)), ?_, ?_⟩
            · intro heq; have : x ∈ s(c, d) := by rw [← heq]; simp
              simp only [Sym2.mem_iff] at this; rcases this with h | h
              · exact hx_not.1 h
              · exact hx_not.2 h
            · intro heq; have : y ∈ s(c, d) := by rw [← heq]; simp
              simp only [Sym2.mem_iff] at this; rcases this with h | h
              · exact hy_not.1 h
              · exact hy_not.2 h
      -- Build embedding f : Fin n ↪ Fin (n + 3) avoiding {x, y, z}
      have hcardS : (Finset.univ \ ({x, y, z} : Finset (Fin (n + 3)))).card = n := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have h3 : ({x, y, z} : Finset (Fin (n + 3))).card = 3 := by
          simp [Finset.card_insert_of_notMem, Ne.symm hyx, Ne.symm hzx, Ne.symm hzy]
        omega
      obtain ⟨f, hf⟩ := exists_emb_avoid_finset ({x, y, z} : Finset (Fin (n + 3))) hcardS
      obtain ⟨b₀, hb₀, hsub⟩ := aliceWins_first_move_on_sub f h (by omega)
      have he₁_notin : s(x, b) ∉ innerEdges f :=
        sym2_not_innerEdges_of_mem f hf (v := x) (by simp) (by simp)
      have hxy_notin : s(x, y) ∉ innerEdges f :=
        sym2_not_innerEdges_of_mem f hf (v := x) (by simp) (by simp)
      have he₂_notin : s(c, d) ∉ innerEdges f := by
        rcases he₂_inc with hx | hy | hz
        · exact sym2_not_innerEdges_of_mem f hf (by simp) hx
        · exact sym2_not_innerEdges_of_mem f hf (by simp) hy
        · exact sym2_not_innerEdges_of_mem f hf (by simp) hz
      have hb_in : Sym2.map f b₀ ∈ innerEdges f := Finset.mem_image.mpr ⟨b₀, hb₀, rfl⟩
      have hb_free : Sym2.map f b₀ ∈
          boardEdges (n + 3) \ (insert s(c, d) (insert s(x, b) ∅) ∪ insert s(x, y) ∅) := by
        refine Finset.mem_sdiff.mpr ⟨innerEdges_subset_boardEdges f hb_in, ?_⟩
        intro hmem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
        rcases hmem with (h | h) | h
        · exact he₂_notin (h ▸ hb_in)
        · exact he₁_notin (h ▸ hb_in)
        · exact hxy_notin (h ▸ hb_in)
      have hne3 : (boardEdges (n + 3) \
          (insert s(c, d) (insert s(x, b) ∅) ∪ insert s(x, y) ∅)).Nonempty := ⟨_, hb_free⟩
      have hcard3 : (boardEdges (n + 3)).card - 3 = (boardEdges (n + 3)).card - 4 + 1 := by
        have hd1 := sdiff_insert_card_lt he₁
        have hd2 := sdiff_insert_right_card_lt hxy_free
        have hd3 := sdiff_insert_card_lt he₂
        have hpos := hne3.card_pos
        have : (boardEdges (n + 3) \ (∅ ∪ ∅)).card = (boardEdges (n + 3)).card := by simp
        omega
      rw [hcard3, firstWins_one_step_false hne3] at hwin3
      have hwin4 := hwin3 (Sym2.map f b₀) hb_free
      have hpull_red : pullEdges f (insert s(c, d) (insert s(x, b) ∅)) = ∅ := by
        rw [pullEdges_insert_notMem f he₂_notin, pullEdges_insert_notMem f he₁_notin, pullEdges_empty]
      have hpull_blue : pullEdges f (insert (Sym2.map f b₀) (insert s(x, y) ∅)) = {b₀} := by
        rw [pullEdges_insert_map f hb₀, pullEdges_insert_notMem f hxy_notin, pullEdges_empty]; rfl
      have hxz_notin : s(x, z) ∉ innerEdges f :=
        sym2_not_innerEdges_of_mem f hf (v := z) (by simp) (by simp)
      have hyz_notin : s(y, z) ∉ innerEdges f :=
        sym2_not_innerEdges_of_mem f hf (v := z) (by simp) (by simp)
      have hcard4 : (boardEdges (n + 3) \
          (insert s(c, d) (insert s(x, b) ∅) ∪ insert (Sym2.map f b₀) (insert s(x, y) ∅))).card ≤
          (boardEdges (n + 3)).card - 4 := by
        have hd1 := sdiff_insert_card_lt he₁
        have hd2 := sdiff_insert_right_card_lt hxy_free
        have hd3 := sdiff_insert_card_lt he₂
        have hd4 := sdiff_insert_right_card_lt hb_free
        have : (boardEdges (n + 3) \ (∅ ∪ ∅)).card = (boardEdges (n + 3)).card := by simp
        omega
      have hsub' : FirstWins n 1 1 (blueWinSub n) (boardEdges n).card false
          (pullEdges f (insert (Sym2.map f b₀) (insert s(x, y) ∅)))
          (pullEdges f (insert s(c, d) (insert s(x, b) ∅))) := by
        rw [hpull_blue, hpull_red]; exact hsub
      exact play_until_outside hn f (Ne.symm hyx) (Ne.symm hzx) (Ne.symm hzy) hf
        s(x, b) s(c, d) (by simp [hyx, hyb]) (by simp [hzx, hzb])
        _ rfl hcard4
        (Finset.insert_subset he₂_board (Finset.singleton_subset_iff.mpr he₁_board))
        (Finset.insert_subset (innerEdges_subset_boardEdges f hb_in) (Finset.singleton_subset_iff.mpr hxy_board))
        (by
          refine Finset.disjoint_insert_right.mpr ⟨?_, ?_⟩
          · exact fun h => (Finset.mem_sdiff.mp hb_free).2 (Finset.mem_union_left _ h)
          · refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
            · exact fun h => he₂_not (Finset.mem_union_right _ h)
            · simp [hxy_ne_e₁.symm])
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (by
          simp only [Finset.mem_union, Finset.mem_insert, not_or]
          refine ⟨⟨hxz_ne_e₂, ?_⟩, ⟨fun h => hxz_notin (h.symm ▸ hb_in), ?_⟩⟩
          · simp [Sym2.eq, Sym2.rel_iff', hzb, hzx]
          · simp [Sym2.eq, Sym2.rel_iff', hzy, hzx])
        (by
          simp only [Finset.mem_union, Finset.mem_insert, not_or]
          refine ⟨⟨hyz_ne_e₂, ?_⟩, ⟨fun h => hyz_notin (h.symm ▸ hb_in), ?_⟩⟩
          · simp [Sym2.eq, Sym2.rel_iff', hyx, hzx, hyb, hzb]
          · simp [Sym2.eq, Sym2.rel_iff', hyx, hzx, hzy])
        (fun e' he' _ => by
          rcases Finset.mem_insert.mp he' with rfl | h1
          · exact Or.inr rfl
          · exact Or.inl (Finset.mem_singleton.mp h1))
        hsub' hwin4

end Erdos778
