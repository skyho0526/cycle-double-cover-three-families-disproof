module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_B1

@[expose] public section

open Classical

namespace F12044i7

lemma aux_B2_open (g : Gap) : IsOpen (gapRegion g) := by
  cases g with
  | above => exact isOpen_lt continuous_const (continuous_apply (1 : Fin 2) : Continuous (fun p : Plane => p 1))
  | below => exact isOpen_lt (continuous_apply (1 : Fin 2) : Continuous (fun p : Plane => p 1)) continuous_const
  | box u i =>
    simp only [gapRegion]
    exact (isOpen_lt continuous_const (continuous_apply (0 : Fin 2) : Continuous (fun p : Plane => p 0))).inter
      ((isOpen_lt (continuous_apply (0 : Fin 2) : Continuous (fun p : Plane => p 0)) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply (1 : Fin 2) : Continuous (fun p : Plane => p 1))).inter
      (isOpen_lt (continuous_apply (1 : Fin 2) : Continuous (fun p : Plane => p 1)) continuous_const)))

lemma aux_B2_convex (g : Gap) : Convex ℝ (gapRegion g) := by
  cases g with
  | above =>
    change Convex ℝ {p : Plane | 2 < p 1}
    exact convex_halfSpace_gt (show IsLinearMap ℝ (fun p : Plane => p 1) from ⟨by intros; rfl, by intros; rfl⟩) 2
  | below =>
    change Convex ℝ {p : Plane | p 1 < 0}
    exact convex_halfSpace_lt (show IsLinearMap ℝ (fun p : Plane => p 1) from ⟨by intros; rfl, by intros; rfl⟩) 0
  | box u i =>
    simp only [gapRegion]
    exact (convex_halfSpace_gt (show IsLinearMap ℝ (fun p : Plane => p 0) from ⟨by intros; rfl, by intros; rfl⟩) _).inter
      ((convex_halfSpace_lt (show IsLinearMap ℝ (fun p : Plane => p 0) from ⟨by intros; rfl, by intros; rfl⟩) _).inter
      ((convex_halfSpace_gt (show IsLinearMap ℝ (fun p : Plane => p 1) from ⟨by intros; rfl, by intros; rfl⟩) _).inter
      (convex_halfSpace_lt (show IsLinearMap ℝ (fun p : Plane => p 1) from ⟨by intros; rfl, by intros; rfl⟩) _)))

theorem gap_region_nonempty (g : Gap) : (gapRegion g).Nonempty := by
  cases g with
  | above => exact ⟨point 0 3, by norm_num [gapRegion, point]⟩
  | below => exact ⟨point 0 (-1), by norm_num [gapRegion, point]⟩
  | box u i =>
    have h : (rowX (if u then top else bottom) i : ℝ) < rowX (if u then top else bottom) (i+1) := by
      exact_mod_cast (row_coordinates (if u then top else bottom)).1 (by omega : i < i+1)
    refine ⟨point (((rowX (if u then top else bottom) i : ℝ) + rowX (if u then top else bottom) (i+1)) / 2) (if u then (3/2 : ℝ) else 1/2), ?_⟩
    cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> norm_num [gapRegion, point] <;> constructor <;> linarith

theorem gap_region_component (g : Gap) (p : Plane) (hp : p ∈ gapRegion g) :
    connectedComponentIn (graphImage strip)ᶜ p = gapRegion g := by
  let other : Set Plane := ⋃ h : {h : Gap // h ≠ g}, gapRegion h.1
  have ho : IsOpen other := isOpen_iUnion fun h => aux_B2_open h.1
  have hd : Disjoint (gapRegion g) other := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hx'
    have hu := (strip_complement_regions x).mp (gap_region_subset_compl g hx)
    exact h.2 (hu.unique hh hx)
  have hc : connectedComponentIn (graphImage strip)ᶜ p ⊆ gapRegion g ∪ other := by
    intro x hx
    obtain ⟨h, hh, _⟩ := (strip_complement_regions x).mp (connectedComponentIn_subset _ _ hx)
    by_cases hg : h = g
    · left; simpa [hg] using hh
    · right; exact Set.mem_iUnion.mpr ⟨⟨h, hg⟩, hh⟩
  apply Set.Subset.antisymm
  · exact IsPreconnected.subset_left_of_subset_union (aux_B2_open g) ho hd hc
      ⟨p, mem_connectedComponentIn (gap_region_subset_compl g hp), hp⟩
      isPreconnected_connectedComponentIn
  · exact (aux_B2_convex g).isPreconnected.subset_connectedComponentIn hp (gap_region_subset_compl g)

end F12044i7
