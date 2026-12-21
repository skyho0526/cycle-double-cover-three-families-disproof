module

public import F12044i7.Defs
public import F12044i7.N_G1

@[expose] public section

open Classical

namespace F12044i7

theorem strip_vertices_infinite : strip.vertices.Infinite := by
  have h : Function.Injective (vertex middle) := by
    intro a b hab
    have h := congrFun hab 0
    simpa [vertex, point, rowX, middle] using h
  have hi := Set.infinite_range_of_injective h
  exact hi.mono (by intro x hx; simp only [strip, Set.mem_iUnion]; exact ⟨middle, hx⟩)

theorem strip_ends_valid (e : StripEdge) :
    (strip.ends e).1 ∈ strip.vertices ∧ (strip.ends e).2 ∈ strip.vertices ∧
      (strip.ends e).1 ≠ (strip.ends e).2 := by
  cases e with
  | horizontal r i =>
    refine ⟨?_, ?_, ?_⟩
    · simp [strip, stripEnds, railVertices]
    · simp [strip, stripEnds, railVertices]
    · intro h
      have hh := congrFun h 0
      have hm := (row_coordinates r).1 (show i < i + 1 by omega)
      simp [strip, stripEnds, vertex, point] at hh
      exact (ne_of_lt (by exact_mod_cast hm)) hh
  | vertical n =>
    have hm : point n middle.val = vertex middle n := by simp [vertex, rowX, middle]
    obtain ⟨i, hi⟩ := (row_vertex_columns (outerRow n) n).2 (Or.inr rfl)
    have ho : point n (outerRow n).val = vertex (outerRow n) i := by simp [vertex, hi]
    refine ⟨?_, ?_, ?_⟩
    · simp [strip, stripEnds, hm, railVertices]
    · simp [strip, stripEnds, ho, railVertices]
    · intro h
      have hh := congrFun h 1
      simp [strip, stripEnds, point, outerRow, middle, top, bottom] at hh
      split at hh <;> norm_num at hh

theorem aux_G2_vertex_eq (r s : Row) (i j : ℤ) :
    vertex r i = vertex s j ↔ r = s ∧ i = j := by
  constructor
  · intro h
    have hy := congrFun h 1
    have hrs : r = s := by
      apply Fin.ext
      simp [vertex, point] at hy
      exact_mod_cast hy
    subst s
    have hx := congrFun h 0
    simp [vertex, point] at hx
    have hx' : rowX r i = rowX r j := by exact_mod_cast hx
    exact ⟨rfl, (row_coordinates r).1.injective hx'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem strip_incident_iff (r : Row) (i : ℤ) (e : StripEdge) :
    incident strip e (vertex r i) ↔ e ∈ star r i := by
  cases e with
  | horizontal s j =>
    simp [incident, strip, stripEnds, star, Finset.mem_insert, Finset.mem_singleton,
      StripEdge.horizontal.injEq, StripEdge.noConfusion, or_false, aux_G2_vertex_eq]
    grind
  | vertical n =>
    have hv : r = middle ∨ r = outerRow (rowX r i) :=
      (row_vertex_columns r (rowX r i)).1 ⟨i, rfl⟩
    simp [incident, strip, stripEnds, star, Finset.mem_insert, Finset.mem_singleton,
      StripEdge.noConfusion, false_or, StripEdge.vertical.injEq]
    constructor
    · intro h
      rcases h with h | h <;> have hx := congrFun h 0 <;>
        simp [point, vertex] at hx <;> exact_mod_cast hx
    · intro h
      subst n
      rcases hv with h | h
      · subst r; simp [vertex, point, rowX, middle]
      · right; simp [vertex, ← h]

theorem strip_star_card (r : Row) (i : ℤ) : (star r i).card = 3 := by
  simp [star, show i - 1 ≠ i by omega]

end F12044i7
