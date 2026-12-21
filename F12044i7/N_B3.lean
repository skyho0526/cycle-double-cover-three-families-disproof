module

public import F12044i7.Defs
public import F12044i7.N_B1
public import F12044i7.N_B2
public import F12044i7.N_G2
public import F12044i7.N_G3

@[expose] public section

open Classical

namespace F12044i7

 theorem gap_region_bounded (g : Gap) :
    Bornology.IsBounded (gapRegion g) ↔ ∃ u i, g = .box u i := by
  cases g with
  | above =>
    simp only [reduceCtorEq, exists_const, iff_false]
    intro h
    have h' := h.image_eval 1
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h'
    have hh := hC (max C 3 + 1) (show max C 3 + 1 ∈ (fun p : Plane => p 1) '' gapRegion .above from ⟨point 0 (max C 3 + 1), by simp [gapRegion, point]; linarith [le_max_right C 3], by simp [point]⟩)
    rw [Real.norm_eq_abs] at hh
    have := le_abs_self (max C 3 + 1)
    linarith [le_max_left C 3]
  | below =>
    simp only [reduceCtorEq, exists_const, iff_false]
    intro h
    have h' := h.image_eval 1
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h'
    have hh := hC (-(max C 0 + 1)) (show -(max C 0 + 1) ∈ (fun p : Plane => p 1) '' gapRegion .below from ⟨point 0 (-(max C 0 + 1)), by simp [gapRegion, point], by simp [point]⟩)
    rw [Real.norm_eq_abs] at hh
    have := neg_le_abs (-(max C 0 + 1))
    linarith [le_max_left C 0]
  | box u i =>
    constructor
    · intro _; exact ⟨u, i, rfl⟩
    · intro _
      let S : Fin 2 → Set ℝ := ![Set.Icc (rowX (if u then top else bottom) i : ℝ) (rowX (if u then top else bottom) (i + 1) : ℝ), Set.Icc (if u then 1 else 0) ((if u then 1 else 0) + 1)]
      apply Bornology.IsBounded.subset (Bornology.IsBounded.pi (S := S) (fun j => by fin_cases j <;> exact Metric.isBounded_Icc _ _))
      intro p hp
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
      intro j
      fin_cases j <;> simp_all [gapRegion, S] <;> constructor <;> linarith

theorem outer_region_frontiers :
    frontier (gapRegion .above) = railLine top ∧ frontier (gapRegion .below) = railLine bottom := by
  have ho : IsOpenMap (fun p : Plane => p 1) := isOpenMap_eval 1
  constructor
  · simpa [gapRegion, railLine, top, Set.preimage, frontier_Ioi] using (ho.preimage_frontier_eq_frontier_preimage (continuous_apply 1) (Set.Ioi (2 : ℝ))).symm
  · simpa [gapRegion, railLine, bottom, Set.preimage, frontier_Iio] using (ho.preimage_frontier_eq_frontier_preimage (continuous_apply 1) (Set.Iio (0 : ℝ))).symm

lemma aux_B3_line (e : StripEdge) (r : Row) (hr : r ≠ middle)
    (h : edgeImage strip e ⊆ railLine r) : ∃ i, e = .horizontal r i := by
  have h0 := h ⟨⟨0, by norm_num⟩, rfl⟩
  have h1 := h ⟨⟨1, by norm_num⟩, rfl⟩
  cases e with
  | horizontal s i =>
    refine ⟨i, ?_⟩
    fin_cases r <;> fin_cases s <;> simp_all [railLine, strip, stripEnds, vertex, point, middle, bottom, top]
  | vertical n =>
    fin_cases r <;> simp_all [railLine, strip, stripEnds, point, middle, bottom, top]

theorem strip_outer_edges (e : StripEdge) :
    outerEdge strip e ↔ ∃ r i, r ≠ middle ∧ e = .horizontal r i := by
  constructor
  · rintro ⟨p, hp, hb, he⟩
    obtain ⟨g, hg, _⟩ := (strip_complement_regions p).mp hp
    rw [gap_region_component g p hg] at hb he
    cases g with
    | above =>
      rw [outer_region_frontiers.1] at he
      obtain ⟨i, hi⟩ := aux_B3_line e top (by decide) he
      exact ⟨top, i, by decide, hi⟩
    | below =>
      rw [outer_region_frontiers.2] at he
      obtain ⟨i, hi⟩ := aux_B3_line e bottom (by decide) he
      exact ⟨bottom, i, by decide, hi⟩
    | box u i =>
      exact False.elim (hb ((gap_region_bounded _).2 ⟨u, i, rfl⟩))
  · rintro ⟨r, i, hr, rfl⟩
    fin_cases r
    · obtain ⟨p, hp⟩ := gap_region_nonempty .below
      refine ⟨p, gap_region_subset_compl _ hp, ?_, ?_⟩
      · rw [gap_region_component _ _ hp]; simpa using (gap_region_bounded .below).not.mpr (by simp)
      · rw [gap_region_component _ _ hp, outer_region_frontiers.2, strip_edge_image]
        intro q hq
        have hh := hq 1
        simpa [edgeBox, strip, stripEnds, vertex, point, railLine, bottom, Set.uIcc] using hh
    · exact False.elim (hr rfl)
    · obtain ⟨p, hp⟩ := gap_region_nonempty .above
      refine ⟨p, gap_region_subset_compl _ hp, ?_, ?_⟩
      · rw [gap_region_component _ _ hp]; simpa using (gap_region_bounded .above).not.mpr (by simp)
      · rw [gap_region_component _ _ hp, outer_region_frontiers.1, strip_edge_image]
        intro q hq
        have hh := hq 1
        simpa [edgeBox, strip, stripEnds, vertex, point, railLine, top, Set.uIcc] using hh

end F12044i7
