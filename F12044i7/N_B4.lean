module

public import F12044i7.Defs
public import F12044i7.N_B3
public import F12044i7.N_G2
public import F12044i7.N_C1

@[expose] public section

open Classical

namespace F12044i7

lemma aux_B4_y (r : Row) (i : ℤ) : vertex r i 1 = (r.val : ℝ) := by
  simp [vertex, point]

lemma aux_B4_boundary (v : Plane) : v ∈ boundaryVertices strip ↔ v ∈ railVertices bottom ∨ v ∈ railVertices top := by
  constructor
  · rintro ⟨e, he, hi⟩
    obtain ⟨r, i, hr, rfl⟩ := (strip_outer_edges e).mp he
    have h : r = bottom ∨ r = top := by
      fin_cases r <;> simp_all [bottom, middle, top]
    simp only [incident, strip, stripEnds, Prod.fst, Prod.snd] at hi
    rcases h with rfl | rfl <;> rcases hi with h | h
    all_goals simp_all [railVertices] <;> aesop
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨.horizontal bottom i, (strip_outer_edges _).2 ⟨bottom, i, by decide, rfl⟩, Or.inl rfl⟩
    · exact ⟨.horizontal top i, (strip_outer_edges _).2 ⟨top, i, by decide, rfl⟩, Or.inl rfl⟩

lemma aux_B4_step_y {v w : Plane} (h : adjacent strip (outerEdge strip) v w) : v 1 = w 1 := by
  obtain ⟨e, he, hv | hv⟩ := h
  all_goals
    obtain ⟨r, i, hr, rfl⟩ := (strip_outer_edges e).1 he
    simp only [strip, stripEnds, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩
    simp [aux_B4_y]

lemma aux_B4_reach_y {v w : Plane} (h : Relation.ReflTransGen (adjacent strip (outerEdge strip)) v w) : v 1 = w 1 := by
  induction h with
  | refl => rfl
  | tail h hs ih => exact ih.trans (aux_B4_step_y hs)

lemma aux_B4_path (r : Row) (hr : r ≠ middle) (i j : ℤ) :
    Relation.ReflTransGen (adjacent strip (outerEdge strip)) (vertex r i) (vertex r j) := by
  have h : ∀ k : ℤ, vertex r k ∉ railVertices middle := by
    intro k ⟨l, hl⟩
    have hy := congrArg (fun p : Plane => p 1) hl
    simp only [aux_B4_y] at hy
    have : r = middle := Fin.ext (by exact_mod_cast hy.symm)
    exact hr this
  have hp := row_path (railVertices middle) r i j (by simp [h])
  apply Relation.ReflTransGen.mono ?_ _ _ hp
  intro v w hs
  obtain ⟨⟨hv, hw, e, he, hend⟩, hy⟩ := hs
  refine ⟨e, ?_, hend⟩
  cases e with
  | horizontal s k =>
    apply (strip_outer_edges _).2
    refine ⟨s, k, ?_, rfl⟩
    intro hsm
    subst s
    have : (strip.ends (.horizontal middle k)).1 ∈ railVertices middle := ⟨k, rfl⟩
    exact he.1 this
  | vertical n =>
    have : (strip.ends (.vertical n)).1 ∈ railVertices middle := ⟨n, by simp [strip, stripEnds, vertex, rowX, middle]⟩
    exact False.elim (he.1 this)

lemma aux_B4_component (r : Row) (hr : r = bottom ∨ r = top) (i : ℤ) :
    {w ∈ boundaryVertices strip | Relation.ReflTransGen (adjacent strip (outerEdge strip)) (vertex r i) w} = railVertices r := by
  have hn : r ≠ middle := by rcases hr with rfl | rfl <;> decide
  ext w
  constructor
  · rintro ⟨hw, hp⟩
    have hy := aux_B4_reach_y hp
    rw [aux_B4_y] at hy
    rcases (aux_B4_boundary w).1 hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [aux_B4_y] at hy
      have : r = bottom := Fin.ext (by exact_mod_cast hy)
      subst r
      exact ⟨j, rfl⟩
    · rw [aux_B4_y] at hy
      have : r = top := Fin.ext (by exact_mod_cast hy)
      subst r
      exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨?_, aux_B4_path r hn i j⟩
    apply (aux_B4_boundary _).2
    rcases hr with rfl | rfl
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

theorem strip_boundary_components :
    boundaryComponents strip = {railVertices bottom, railVertices top} := by
  ext s
  simp only [boundaryComponents, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases (aux_B4_boundary v).1 hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (aux_B4_component bottom (Or.inl rfl) i)
    · exact Or.inr (aux_B4_component top (Or.inr rfl) i)
  · rintro (rfl | rfl)
    · exact ⟨vertex bottom 0, (aux_B4_boundary _).2 (Or.inl ⟨0, rfl⟩), (aux_B4_component bottom (Or.inl rfl) 0).symm⟩
    · exact ⟨vertex top 0, (aux_B4_boundary _).2 (Or.inr ⟨0, rfl⟩), (aux_B4_component top (Or.inr rfl) 0).symm⟩

theorem strip_boundary_count :
    finiteBoundaryComponents strip ∧ (boundaryComponents strip).ncard = 2 := by
  have hne : railVertices bottom ≠ railVertices top := by
    intro h
    have hv : vertex bottom 0 ∈ railVertices top := h ▸ (show vertex bottom 0 ∈ railVertices bottom from ⟨0, rfl⟩)
    obtain ⟨i, hi⟩ := hv
    have hy := congrArg (fun p : Plane => p 1) hi
    simp [aux_B4_y, bottom, top] at hy
  constructor
  · change (boundaryComponents strip).Finite
    rw [strip_boundary_components]
    exact Set.toFinite _
  · rw [strip_boundary_components]
    simp [Set.ncard_insert_of_notMem, hne]


end F12044i7
