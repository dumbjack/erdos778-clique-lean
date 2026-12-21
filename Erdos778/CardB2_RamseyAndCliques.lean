module

public import Erdos778.Defs

@[expose] public section

namespace Erdos778

theorem cliqueNum_le_iff {n k : ℕ} {G : SimpleGraph (Fin n)} :
    G.cliqueNum ≤ k ↔ ∀ s : Finset (Fin n), G.IsClique (s : Set (Fin n)) → s.card ≤ k := by
  constructor
  · intro hk s hs
    exact le_trans hs.card_le_cliqueNum hk
  · intro h
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    exact h s hs.isClique

theorem le_cliqueNum_of_isNClique {n k : ℕ} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (hs : G.IsNClique k s) : k ≤ G.cliqueNum := by
  rw [← hs.card_eq]
  exact hs.isClique.card_le_cliqueNum

theorem cliqueNum_pos {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) : 1 ≤ G.cliqueNum := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite

theorem cliqueNum_mono {n : ℕ} {s t : Finset (Sym2 (Fin n))} (h : s ⊆ t) :
    (graphOf s).cliqueNum ≤ (graphOf t).cliqueNum := by
  rw [cliqueNum_le_iff]
  intro C hC
  refine le_cliqueNum_of_isNClique (s := C) ⟨?_, rfl⟩
  intro x hx y hy hxy
  have hadj := hC hx hy hxy
  simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj ⊢
  exact ⟨h hadj.1, hadj.2⟩

theorem cliqueNum_image_emb {n m : ℕ} (hn : 1 ≤ n) (f : Fin n ↪ Fin m)
    (s : Finset (Sym2 (Fin n))) :
    (graphOf (s.image (Sym2.map f))).cliqueNum = (graphOf s).cliqueNum := by
  apply le_antisymm
  · rw [cliqueNum_le_iff]
    intro C hC
    by_cases h1 : C.card ≤ 1
    · exact le_trans h1 (cliqueNum_pos hn _)
    · let D : Finset (Fin n) := Finset.univ.filter fun x => f x ∈ C
      have hD_clique : (graphOf s).IsClique (D : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hadj := hC hx hy (f.injective.ne hxy)
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image] at hadj ⊢
        refine ⟨?_, hxy⟩
        obtain ⟨e, he, hmap⟩ := hadj.1
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at hmap
          rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [← f.injective ha, ← f.injective hb]
            exact he
          · rw [← f.injective ha, ← f.injective hb, Sym2.eq_swap]
            exact he
      have hC_sub : C ⊆ D.image f := by
        intro u hu
        have hpos : 0 < (C.erase u).card := by
          rw [Finset.card_erase_of_mem hu]
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        have hvC : v ∈ C := Finset.mem_of_mem_erase hv
        have hadj := hC hu hvC (Ne.symm hvu)
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image] at hadj
        obtain ⟨e, _, hmap⟩ := hadj.1
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at hmap
          rcases hmap with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact Finset.mem_image.mpr ⟨a, by simp [D, ha, hu], ha⟩
          · exact Finset.mem_image.mpr ⟨b, by simp [D, hb, hu], hb⟩
      exact le_trans (Finset.card_le_card hC_sub)
        (le_trans Finset.card_image_le hD_clique.card_le_cliqueNum)
  · rw [cliqueNum_le_iff]
    intro D hD
    have hcl : (graphOf (s.image (Sym2.map f))).IsClique ((D.image f) : Set (Fin m)) := by
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_image] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      have hxy : x ≠ y := fun h => huv (congrArg f h)
      have hadj := hD hx hy hxy
      simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image] at hadj ⊢
      exact ⟨⟨s(x, y), hadj.1, by simp⟩, huv⟩
    calc D.card = (D.image f).card := (Finset.card_image_of_injective D f.injective).symm
      _ ≤ (graphOf (s.image (Sym2.map f))).cliqueNum := hcl.card_le_cliqueNum

private lemma isClique_triple {n : ℕ} {s : Finset (Sym2 (Fin n))} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e1 : s(a, b) ∈ s) (e2 : s(a, c) ∈ s) (e3 : s(b, c) ∈ s) :
    3 ≤ (graphOf s).cliqueNum := by
  refine le_cliqueNum_of_isNClique (s := {a, b, c}) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨?_, hxy⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact e1
    · exact e2
    · rwa [Sym2.eq_swap]
    · exact absurd rfl hxy
    · exact e3
    · rwa [Sym2.eq_swap]
    · rwa [Sym2.eq_swap]
    · exact absurd rfl hxy
  · simp [Finset.card_insert_of_notMem, hab, hac, hbc]

theorem ramsey_3_3 {n : ℕ} (hn : 6 ≤ n) (red blue : Finset (Sym2 (Fin n)))
    (hcov : boardEdges n ⊆ red ∪ blue) :
    3 ≤ (graphOf red).cliqueNum ∨ 3 ≤ (graphOf blue).cliqueNum := by
  let v : Fin n := ⟨0, by omega⟩
  let R : Finset (Fin n) := (Finset.univ.erase v).filter fun w => s(v, w) ∈ red
  let B : Finset (Fin n) := (Finset.univ.erase v).filter fun w => s(v, w) ∉ red
  have hcard : R.card + B.card = n - 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.erase v) (p := fun w => s(v, w) ∈ red)
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h
    exact h
  by_cases hR : 3 ≤ R.card
  · by_cases hpair : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ s(x, y) ∈ red
    · obtain ⟨x, hx, y, hy, hxy, hredxy⟩ := hpair
      left
      simp only [R, Finset.mem_filter, Finset.mem_erase] at hx hy
      exact isClique_triple (Ne.symm hx.1.1) (Ne.symm hy.1.1) hxy hx.2 hy.2 hredxy
    · right
      push Not at hpair
      have hcl : (graphOf blue).IsClique (R : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hx hy ⊢
        have hmem : s(x, y) ∈ red ∪ blue := hcov (by simp [boardEdges, hxy])
        exact ⟨(Finset.mem_union.mp hmem).resolve_left (hpair x hx y hy hxy), hxy⟩
      exact le_trans hR hcl.card_le_cliqueNum
  · have hB : 3 ≤ B.card := by omega
    by_cases hpair : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ s(x, y) ∈ blue
    · obtain ⟨x, hx, y, hy, hxy, hbluexy⟩ := hpair
      right
      simp only [B, Finset.mem_filter, Finset.mem_erase] at hx hy
      have hbv : ∀ w, w ≠ v → s(v, w) ∉ red → s(v, w) ∈ blue := fun w hw hnred =>
        (Finset.mem_union.mp (hcov (by simp [boardEdges, Ne.symm hw]))).resolve_left hnred
      exact isClique_triple (Ne.symm hx.1.1) (Ne.symm hy.1.1) hxy
        (hbv x hx.1.1 hx.2) (hbv y hy.1.1 hy.2) hbluexy
    · left
      push Not at hpair
      have hcl : (graphOf red).IsClique (B : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hx hy ⊢
        have hmem : s(x, y) ∈ red ∪ blue := hcov (by simp [boardEdges, hxy])
        exact ⟨(Finset.mem_union.mp hmem).resolve_right (hpair x hx y hy hxy), hxy⟩
      exact le_trans hB hcl.card_le_cliqueNum

theorem ramsey_3_4 {n : ℕ} (hn : 10 ≤ n) (red blue : Finset (Sym2 (Fin n)))
    (hcov : boardEdges n ⊆ red ∪ blue) :
    3 ≤ (graphOf red).cliqueNum ∨ 4 ≤ (graphOf blue).cliqueNum := by
  let v : Fin n := ⟨0, by omega⟩
  let R : Finset (Fin n) := (Finset.univ.erase v).filter fun w => s(v, w) ∈ red
  let B : Finset (Fin n) := (Finset.univ.erase v).filter fun w => s(v, w) ∉ red
  have hcard : R.card + B.card = n - 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.erase v) (p := fun w => s(v, w) ∈ red)
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h
    exact h
  by_cases hR : 4 ≤ R.card
  · by_cases hpair : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ s(x, y) ∈ red
    · obtain ⟨x, hx, y, hy, hxy, hredxy⟩ := hpair
      left
      simp only [R, Finset.mem_filter, Finset.mem_erase] at hx hy
      exact isClique_triple (Ne.symm hx.1.1) (Ne.symm hy.1.1) hxy hx.2 hy.2 hredxy
    · right
      push Not at hpair
      have hcl : (graphOf blue).IsClique (R : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hx hy ⊢
        have hmem : s(x, y) ∈ red ∪ blue := hcov (by simp [boardEdges, hxy])
        exact ⟨(Finset.mem_union.mp hmem).resolve_left (hpair x hx y hy hxy), hxy⟩
      exact le_trans hR hcl.card_le_cliqueNum
  · have hB : 6 ≤ B.card := by omega
    let e : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
    let f : Fin B.card ↪ Fin n :=
      ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
    let red' : Finset (Sym2 (Fin B.card)) :=
      (boardEdges B.card).filter fun ed => Sym2.map f ed ∈ red
    let blue' : Finset (Sym2 (Fin B.card)) :=
      (boardEdges B.card).filter fun ed => Sym2.map f ed ∈ blue
    have hcov' : boardEdges B.card ⊆ red' ∪ blue' := by
      intro ed hed
      have hmap : Sym2.map f ed ∈ boardEdges n := by
        induction ed using Sym2.ind with
        | _ a b =>
          simp [boardEdges] at hed ⊢
          exact hed
      rcases Finset.mem_union.mp (hcov hmap) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hed, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hed, h⟩)
    rcases ramsey_3_3 hB red' blue' hcov' with hred' | hblue'
    · left
      obtain ⟨C, hC⟩ := (graphOf red').exists_isNClique_cliqueNum
      have hcl : (graphOf red).IsClique ((C.image f) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_image] at hx hy
        obtain ⟨i, hi, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := hy
        have hij : i ≠ j := fun h => hxy (congrArg f h)
        have hadj := hC.isClique hi hj hij
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, red',
          Finset.mem_filter, Sym2.map_mk] at hadj ⊢
        exact ⟨hadj.1.2, hxy⟩
      calc 3 ≤ (graphOf red').cliqueNum := hred'
        _ = C.card := hC.card_eq.symm
        _ = (C.image f).card := (Finset.card_image_of_injective C f.injective).symm
        _ ≤ (graphOf red).cliqueNum := hcl.card_le_cliqueNum
    · right
      obtain ⟨C, hC⟩ := (graphOf blue').exists_isNClique_cliqueNum
      have hv_not : v ∉ C.image f := by
        intro hv
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
        have hmemB : v ∈ B := hi ▸ (e.symm i).property
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmemB).1).1 rfl
      have hbv : ∀ i : Fin B.card, s(v, f i) ∈ blue := by
        intro i
        have hmemB : f i ∈ B := (e.symm i).property
        simp only [B, Finset.mem_filter, Finset.mem_erase] at hmemB
        exact (Finset.mem_union.mp (hcov (by simp [boardEdges, Ne.symm hmemB.1.1]))).resolve_left
          hmemB.2
      have hcl : (graphOf blue).IsClique (((insert v (C.image f)) : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx hy
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
        refine ⟨?_, hxy⟩
        rcases hx with rfl | ⟨i, hi, rfl⟩
        · rcases hy with rfl | ⟨j, hj, rfl⟩
          · exact absurd rfl hxy
          · exact hbv j
        · rcases hy with rfl | ⟨j, hj, rfl⟩
          · rw [Sym2.eq_swap]
            exact hbv i
          · have hij : i ≠ j := fun h => hxy (congrArg f h)
            have hadj := hC.isClique hi hj hij
            simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, blue',
              Finset.mem_filter, Sym2.map_mk] at hadj
            exact hadj.1.2
      calc 4 ≤ (graphOf blue').cliqueNum + 1 := Nat.succ_le_succ hblue'
        _ = C.card + 1 := by rw [hC.card_eq]
        _ = (C.image f).card + 1 := by rw [Finset.card_image_of_injective C f.injective]
        _ = (insert v (C.image f)).card := (Finset.card_insert_of_notMem hv_not).symm
        _ ≤ (graphOf blue).cliqueNum := hcl.card_le_cliqueNum

theorem cliqueNum_add_one_vertex {m : ℕ} (red : Finset (Sym2 (Fin m))) (u : Fin m) :
    (graphOf red).cliqueNum ≤ (graphOf (red.filter fun e => u ∉ e)).cliqueNum + 1 := by
  rw [cliqueNum_le_iff]
  intro C hC
  have hcl : (graphOf (red.filter fun e => u ∉ e)).IsClique ((C.erase u) : Set (Fin m)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_erase] at hx hy
    have hadj := hC hx.2 hy.2 hxy
    simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_filter,
      Sym2.mem_iff] at hadj ⊢
    refine ⟨⟨hadj.1, ?_⟩, hadj.2⟩
    rintro (rfl | rfl)
    · exact hx.1 rfl
    · exact hy.1 rfl
  have hle : (C.erase u).card ≤ (graphOf (red.filter fun e => u ∉ e)).cliqueNum :=
    hcl.card_le_cliqueNum
  by_cases hu : u ∈ C
  · have := Finset.card_erase_of_mem hu
    omega
  · rw [Finset.erase_eq_of_notMem hu] at hle
    omega

theorem cliqueNum_add_two_paired_vertices {m : ℕ} (red : Finset (Sym2 (Fin m)))
    (u₁ u₂ : Fin m)
    (hpair : ∀ w : Fin m, w ≠ u₁ → w ≠ u₂ → ¬ (s(u₁, w) ∈ red ∧ s(u₂, w) ∈ red)) :
    (graphOf red).cliqueNum ≤
      max ((graphOf (red.filter fun e => u₁ ∉ e ∧ u₂ ∉ e)).cliqueNum + 1) 2 := by
  rw [cliqueNum_le_iff]
  intro C hC
  by_cases hboth : u₁ ∈ C ∧ u₂ ∈ C
  · have hsub : C ⊆ {u₁, u₂} := by
      intro w hw
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h1 := hC hboth.1 hw (Ne.symm hnot.1)
      have h2 := hC hboth.2 hw (Ne.symm hnot.2)
      simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at h1 h2
      exact hpair w hnot.1 hnot.2 ⟨h1.1, h2.1⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two (le_max_right _ _))
  · let C' : Finset (Fin m) := (C.erase u₁).erase u₂
    have hcl : (graphOf (red.filter fun e => u₁ ∉ e ∧ u₂ ∉ e)).IsClique (C' : Set (Fin m)) := by
      intro x hx y hy hxy
      simp only [C', Finset.mem_coe, Finset.mem_erase] at hx hy
      have hadj := hC hx.2.2 hy.2.2 hxy
      simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_filter,
        Sym2.mem_iff] at hadj ⊢
      refine ⟨⟨hadj.1, ?_, ?_⟩, hadj.2⟩
      · rintro (rfl | rfl)
        · exact hx.2.1 rfl
        · exact hy.2.1 rfl
      · rintro (rfl | rfl)
        · exact hx.1 rfl
        · exact hy.1 rfl
    have hle : C'.card ≤ (graphOf (red.filter fun e => u₁ ∉ e ∧ u₂ ∉ e)).cliqueNum :=
      hcl.card_le_cliqueNum
    have hcard : C.card ≤ C'.card + 1 := by
      by_cases h1 : u₁ ∈ C
      · have h2 : u₂ ∉ C := fun h2 => hboth ⟨h1, h2⟩
        have hC' : C' = C.erase u₁ := Finset.erase_eq_of_notMem (by simp [h2])
        rw [hC', Finset.card_erase_of_mem h1]
        omega
      · have hC' : C' = C.erase u₂ := by simp [C', Finset.erase_eq_of_notMem h1]
        by_cases h2 : u₂ ∈ C
        · rw [hC', Finset.card_erase_of_mem h2]
          omega
        · rw [hC', Finset.erase_eq_of_notMem h2]
          omega
    exact le_trans (le_trans hcard (Nat.succ_le_succ hle)) (le_max_left _ _)

theorem cliqueNum_add_three_vertices {m : ℕ} (red : Finset (Sym2 (Fin m)))
    (u v₁ v₂ : Fin m)
    (huv₁ : s(u, v₁) ∉ red) (huv₂ : s(u, v₂) ∉ red)
    (hcommon : (Finset.univ.filter fun w : Fin m =>
      w ≠ u ∧ w ≠ v₁ ∧ w ≠ v₂ ∧ s(v₁, w) ∈ red ∧ s(v₂, w) ∈ red).card ≤ 2) :
    (graphOf red).cliqueNum ≤
      max ((graphOf (red.filter fun e => u ∉ e ∧ v₁ ∉ e ∧ v₂ ∉ e)).cliqueNum + 1) 4 := by
  rw [cliqueNum_le_iff]
  intro C hC
  by_cases hboth : v₁ ∈ C ∧ v₂ ∈ C
  · let common : Finset (Fin m) := Finset.univ.filter fun w : Fin m =>
      w ≠ u ∧ w ≠ v₁ ∧ w ≠ v₂ ∧ s(v₁, w) ∈ red ∧ s(v₂, w) ∈ red
    have hsub : C ⊆ {v₁, v₂} ∪ common := by
      intro w hw
      by_cases hw1 : w = v₁
      · simp [hw1]
      by_cases hw2 : w = v₂
      · simp [hw2]
      have hwu : w ≠ u := by
        rintro rfl
        have hadj := hC hw hboth.1 hw1
        simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
        exact huv₁ hadj.1
      have h1 := hC hboth.1 hw (Ne.symm hw1)
      have h2 := hC hboth.2 hw (Ne.symm hw2)
      simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at h1 h2
      exact Finset.mem_union_right _ (by simp [common, hwu, hw1, hw2, h1.1, h2.1])
    have hle4 : C.card ≤ 4 := calc
      C.card ≤ ({v₁, v₂} ∪ common).card := Finset.card_le_card hsub
      _ ≤ ({v₁, v₂} : Finset (Fin m)).card + common.card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add Finset.card_le_two hcommon
      _ = 4 := rfl
    exact le_trans hle4 (le_max_right _ _)
  · let C' : Finset (Fin m) := ((C.erase u).erase v₁).erase v₂
    have hcl : (graphOf (red.filter fun e => u ∉ e ∧ v₁ ∉ e ∧ v₂ ∉ e)).IsClique
        (C' : Set (Fin m)) := by
      intro x hx y hy hxy
      simp only [C', Finset.mem_coe, Finset.mem_erase] at hx hy
      have hadj := hC hx.2.2.2 hy.2.2.2 hxy
      simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_filter,
        Sym2.mem_iff] at hadj ⊢
      refine ⟨⟨hadj.1, ?_, ?_, ?_⟩, hadj.2⟩
      · rintro (rfl | rfl)
        · exact hx.2.2.1 rfl
        · exact hy.2.2.1 rfl
      · rintro (rfl | rfl)
        · exact hx.2.1 rfl
        · exact hy.2.1 rfl
      · rintro (rfl | rfl)
        · exact hx.1 rfl
        · exact hy.1 rfl
    have hle : C'.card ≤ (graphOf (red.filter fun e => u ∉ e ∧ v₁ ∉ e ∧ v₂ ∉ e)).cliqueNum :=
      hcl.card_le_cliqueNum
    have hcard : C.card ≤ C'.card + 1 := by
      by_cases hu : u ∈ C
      · have hv1_not : v₁ ∉ C.erase u := by
          intro h
          simp only [Finset.mem_erase] at h
          have hadj := hC hu h.2 (Ne.symm h.1)
          simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
          exact huv₁ hadj.1
        have hv2_not : v₂ ∉ C.erase u := by
          intro h
          simp only [Finset.mem_erase] at h
          have hadj := hC hu h.2 (Ne.symm h.1)
          simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
          exact huv₂ hadj.1
        have hC' : C' = C.erase u := by
          simp [C', Finset.erase_eq_of_notMem hv1_not, Finset.erase_eq_of_notMem hv2_not]
        rw [hC', Finset.card_erase_of_mem hu]
        omega
      · have hC' : C' = (C.erase v₁).erase v₂ := by simp [C', Finset.erase_eq_of_notMem hu]
        by_cases h1 : v₁ ∈ C
        · have h2 : v₂ ∉ C := fun h2 => hboth ⟨h1, h2⟩
          rw [hC', Finset.erase_eq_of_notMem (by simp [h2]), Finset.card_erase_of_mem h1]
          omega
        · rw [hC', Finset.erase_eq_of_notMem h1]
          by_cases h2 : v₂ ∈ C
          · rw [Finset.card_erase_of_mem h2]
            omega
          · rw [Finset.erase_eq_of_notMem h2]
            omega
    exact le_trans (le_trans hcard (Nat.succ_le_succ hle)) (le_max_left _ _)

end Erdos778
