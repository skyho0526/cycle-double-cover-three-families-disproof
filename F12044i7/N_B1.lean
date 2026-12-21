module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_G2
public import F12044i7.N_G3

@[expose] public section

open Classical

namespace F12044i7

theorem strip_graph_image :
    graphImage strip = (⋃ r, railLine r) ∪ ⋃ n, edgeBox (.vertical n) := by
  ext p
  simp only [graphImage, Set.mem_union, Set.mem_iUnion, strip_edge_image]
  constructor
  · rintro (hv | ⟨e, he⟩)
    · left
      simp only [strip, Set.mem_iUnion, railVertices, Set.mem_range] at hv
      rcases hv with ⟨r, i, rfl⟩
      exact ⟨r, by simp [railLine, vertex, point]⟩
    · cases e with
      | vertical n => exact Or.inr ⟨n, he⟩
      | horizontal r i =>
        left
        refine ⟨r, ?_⟩
        have h := he 1
        simpa [edgeBox, strip, stripEnds, vertex, point, railLine] using h
  · rintro (⟨r, hr⟩ | ⟨n, hn⟩)
    · right
      let i := leftIndex r ⌊p 0⌋
      refine ⟨.horizontal r i, ?_⟩
      intro j
      fin_cases j
      · have hb := left_index_bounds r ⌊p 0⌋
        have hfloor := Int.floor_le (p 0)
        have hceil := Int.lt_floor_add_one (p 0)
        change p 0 ∈ Set.uIcc (rowX r i : ℝ) (rowX r (i + 1) : ℝ)
        have hlo : (rowX r i : ℝ) ≤ p 0 := (Int.cast_le.mpr hb.1).trans hfloor
        have hhi : p 0 ≤ (rowX r (i + 1) : ℝ) := by
          have hh : (⌊p 0⌋ : ℝ) + 1 ≤ (rowX r (i + 1) : ℝ) := by exact_mod_cast hb.2
          linarith
        exact Set.mem_uIcc_of_le hlo hhi
      · simpa [strip, stripEnds, vertex, point, railLine] using hr
    · exact Or.inr ⟨.vertical n, hn⟩

theorem aux_B1_no_between (r : Row) (i n : ℤ) (hv : HasVertexAt r n)
    (hlo : (rowX r i : ℝ) < n) (hhi : (n : ℝ) < rowX r (i + 1)) : False := by
  obtain ⟨j, hj⟩ := hv
  have ha : rowX r i < rowX r j := by exact_mod_cast (show (rowX r i : ℝ) < (rowX r j : ℝ) by simpa [hj] using hlo)
  have hb : rowX r j < rowX r (i + 1) := by exact_mod_cast (show (rowX r j : ℝ) < (rowX r (i + 1) : ℝ) by simpa [hj] using hhi)
  have hc : i < j := (row_coordinates r).1.lt_iff_lt.mp ha
  have hd : j < i + 1 := (row_coordinates r).1.lt_iff_lt.mp hb
  omega

theorem aux_B1_region_subset (g : Gap) : gapRegion g ⊆ (graphImage strip)ᶜ := by
  intro p hp
  rw [strip_graph_image]
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists]
  constructor
  · intro r hr
    cases g with
    | above =>
      simp [gapRegion] at hp
      fin_cases r <;> simp [railLine, bottom, middle, top] at hr <;> linarith
    | below =>
      simp [gapRegion] at hp
      fin_cases r <;> simp [railLine, bottom, middle, top] at hr <;> linarith
    | box u i =>
      cases u <;> fin_cases r <;> simp [gapRegion, railLine, bottom, middle, top] at hp hr <;> linarith
  · intro n hn
    cases g with
    | above =>
      have hh := hn 1
      simp [edgeBox, strip, stripEnds, point, middle, outerRow, top, bottom, Set.mem_uIcc] at hh
      simp [gapRegion] at hp
      split_ifs at hh <;> norm_num at hh <;> rcases hh with hh | hh <;> linarith
    | below =>
      have hh := hn 1
      simp [edgeBox, strip, stripEnds, point, middle, outerRow, top, bottom, Set.mem_uIcc] at hh
      simp [gapRegion] at hp
      split_ifs at hh <;> norm_num at hh <;> rcases hh with hh | hh <;> linarith
    | box u i =>
      have hx := hn 0
      have hy := hn 1
      simp [strip, stripEnds, point, middle, outerRow, top, bottom, Set.mem_uIcc] at hx hy
      cases u <;> simp [gapRegion, top, bottom] at hp
      all_goals split_ifs at hy <;> norm_num at hy
      all_goals rcases hy with hy | hy <;> try linarith
      case neg.inr =>
        apply aux_B1_no_between bottom i n
        · apply (row_vertex_columns _ n).2; right; simp [outerRow, bottom, top, *]
        · simpa [hx, bottom] using hp.1
        · simpa [hx, bottom] using hp.2.1
      case pos.inl =>
        apply aux_B1_no_between top i n
        · apply (row_vertex_columns _ n).2; right; simp [outerRow, bottom, top, *]
        · simpa [hx, top] using hp.1
        · simpa [hx, top] using hp.2.1

theorem aux_B1_box_unique (r : Row) (i j : ℤ) (x : ℝ)
    (hi : (rowX r i : ℝ) < x ∧ x < rowX r (i + 1))
    (hj : (rowX r j : ℝ) < x ∧ x < rowX r (j + 1)) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with hij | hji
  · have hh : rowX r (i + 1) ≤ rowX r j := (row_coordinates r).1.monotone (by omega)
    have hh' : (rowX r (i + 1) : ℝ) ≤ rowX r j := by exact_mod_cast hh
    linarith [hi.2, hj.1]
  · have hh : rowX r (j + 1) ≤ rowX r i := (row_coordinates r).1.monotone (by omega)
    have hh' : (rowX r (j + 1) : ℝ) ≤ rowX r i := by exact_mod_cast hh
    linarith [hj.2, hi.1]

theorem strip_complement_regions (p : Plane) :
    p ∈ (graphImage strip)ᶜ ↔ ∃! g, p ∈ gapRegion g := by
  constructor
  · intro h
    rw [strip_graph_image] at h
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h
    have h0 : p 1 ≠ 0 := by
      intro he
      apply h.1 bottom
      simpa [railLine, bottom] using he
    have h1 : p 1 ≠ 1 := by
      intro he
      apply h.1 middle
      simpa [railLine, middle] using he
    have h2 : p 1 ≠ 2 := by
      intro he
      apply h.1 top
      simpa [railLine, top] using he
    have hex : ∃ g, p ∈ gapRegion g := by
      by_cases ha : 2 < p 1
      · exact ⟨.above, ha⟩
      by_cases hb : p 1 < 0
      · exact ⟨.below, hb⟩
      have hlow : 0 < p 1 := lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm h0)
      have hhigh : p 1 < 2 := lt_of_le_of_ne (le_of_not_gt ha) h2
      let u : Bool := decide (1 < p 1)
      let r : Row := if u then top else bottom
      let i := leftIndex r ⌊p 0⌋
      have hy : (if u then (1 : ℝ) else 0) < p 1 ∧
          p 1 < (if u then (1 : ℝ) else 0) + 1 := by
        dsimp [u]; split_ifs <;> simp_all <;> have := lt_or_gt_of_ne h1 <;> rcases this with hh | hh <;> linarith
      have hbnd := left_index_bounds r ⌊p 0⌋
      have hlo : (rowX r i : ℝ) ≤ p 0 := (Int.cast_le.mpr hbnd.1).trans (Int.floor_le _)
      have hhi : p 0 < (rowX r (i + 1) : ℝ) := by
        have hh : (⌊p 0⌋ : ℝ) + 1 ≤ (rowX r (i + 1) : ℝ) := by exact_mod_cast hbnd.2
        linarith [Int.lt_floor_add_one (p 0)]
      have hne : (rowX r i : ℝ) ≠ p 0 := by
        intro he
        have hv : r = outerRow (rowX r i) := by
          have hh := (row_vertex_columns r (rowX r i)).1 ⟨i, rfl⟩
          rcases hh with hh | hh
          · dsimp [r] at hh; split_ifs at hh <;> simp [top, bottom, middle] at hh
          · exact hh
        apply h.2 (rowX r i)
        intro j
        fin_cases j
        · simp [edgeBox, strip, stripEnds, point, he]
        · dsimp [edgeBox, strip, stripEnds, point]
          rw [← hv]
          dsimp [r] at hy ⊢
          split_ifs at hy ⊢ <;> simp only [top, bottom, middle, Fin.val_ofNat] at ⊢
          · apply Set.mem_uIcc_of_le <;> norm_num <;> linarith
          · apply Set.mem_uIcc_of_ge <;> norm_num <;> linarith
      refine ⟨.box u i, ?_⟩
      simpa [gapRegion, r] using (show (rowX r i : ℝ) < p 0 ∧ p 0 < rowX r (i + 1) ∧
        (if u then (1 : ℝ) else 0) < p 1 ∧ p 1 < (if u then (1 : ℝ) else 0) + 1 from ⟨lt_of_le_of_ne hlo hne, hhi, hy⟩)
    obtain ⟨g, hg⟩ := hex
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    cases g <;> cases g' <;> simp [gapRegion] at hg hg' ⊢
    all_goals try linarith
    all_goals try (rename_i u i v j; cases u <;> cases v <;> simp [gapRegion, top, bottom] at hg hg' ⊢ <;> try linarith <;> congr 1 <;> exact aux_B1_box_unique _ _ _ _ ⟨hg.1, hg.2.1⟩ ⟨hg'.1, hg'.2.1⟩)
    all_goals try (exact aux_B1_box_unique _ _ _ _ ⟨hg'.1, hg'.2.1⟩ ⟨hg.1, hg.2.1⟩)
    all_goals try (rename_i u i; cases u <;> simp [gapRegion, top, bottom] at hg hg' ⊢ <;> linarith)
  · rintro ⟨g, hg, hu⟩
    exact aux_B1_region_subset g hg

theorem gap_region_subset_compl (g : Gap) : gapRegion g ⊆ (graphImage strip)ᶜ := by
  exact aux_B1_region_subset g

end F12044i7
