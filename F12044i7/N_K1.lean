module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_G2
public import F12044i7.N_P4

@[expose] public section

open Classical

namespace F12044i7

theorem strip_cut_edges (n : ℤ) :
    (∀ e, e ∈ cut n ↔ Crosses strip {p : Plane | p 0 ≤ (n : ℝ)} e) ∧
      (cut n).card = 3 := by
  constructor
  · intro e
    cases e with
    | vertical k => simp [cut, cutEdge, Crosses, strip, stripEnds, point]
    | horizontal r i =>
      simp only [cut, Finset.mem_image, Finset.mem_univ, true_and, cutEdge,
        StripEdge.horizontal.injEq, Crosses, strip, stripEnds, vertex, point,
        Set.mem_setOf_eq, Matrix.cons_val_zero]
      have hb := left_index_bounds r n
      have hm := (row_coordinates r).1
      constructor
      · rintro ⟨s, hs, hi⟩
        subst s; subst i
        exact Or.inl ⟨by exact_mod_cast hb.1, by exact_mod_cast (not_le.mpr hb.2)⟩
      · intro h
        have hinc : rowX r i < rowX r (i + 1) := hm (by omega)
        have hi : rowX r i ≤ n ∧ n < rowX r (i+1) := by
          rcases h with h | h
          · constructor
            · exact_mod_cast h.1
            · exact_mod_cast (lt_of_not_ge h.2)
          · have : (rowX r i : ℝ) < rowX r (i+1) := by exact_mod_cast hinc
            exfalso; linarith
        have heq : i = leftIndex r n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hm.monotone (show i + 1 ≤ leftIndex r n by omega)
            omega
          · have := hm.monotone (show leftIndex r n + 1 ≤ i by omega)
            omega
        exact ⟨r, rfl, heq.symm⟩
  · rw [cut, Finset.card_image_iff.mpr]
    · decide
    · intro a ha b hb h
      exact (StripEdge.horizontal.inj h).1

theorem strip_rainbow {I : Type} {C : I → Finset StripEdge} {colour : I → Fin 3}
    {m : StripEdge → Fin 3} (hCycle : ∀ i, cycle strip (C i))
    (hDisjoint : ∀ i j, i ≠ j → colour i = colour j → Disjoint (C i) (C j))
    (hMissing : ∀ e c, Uses C colour e c ↔ m e ≠ c) :
    VertexRainbow m ∧ CutRainbow m := by
  constructor
  · intro v hv
    simp only [strip, Set.mem_iUnion, railVertices, Set.mem_range] at hv
    obtain ⟨r, i, rfl⟩ := hv
    have hcut : ∀ e, e ∈ star r i ↔ Crosses strip {vertex r i} e := by
      intro e
      rw [← strip_incident_iff]
      have hn := (strip_ends_valid e).2.2
      simp only [Crosses, Set.mem_singleton_iff, incident]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨h, fun h2 => hn (h.trans h2.symm)⟩
        · exact Or.inr ⟨h, fun h1 => hn (h1.trans h.symm)⟩
      · rintro (h | h) <;> tauto
    have hh := three_cut_rainbow (G := strip) (C := C) (colour := colour) (m := m)
      (S := {vertex r i}) (D := star r i) (fun e => (strip_ends_valid e).2.2)
      hCycle hDisjoint hMissing hcut (strip_star_card r i)
    intro a ha b hb hab
    exact hh.2 ((strip_incident_iff r i a).1 ha) ((strip_incident_iff r i b).1 hb) hab
  · intro n a b hab
    have hh := three_cut_rainbow (G := strip) (C := C) (colour := colour) (m := m)
      (S := {p : Plane | p 0 ≤ (n : ℝ)}) (D := cut n)
      (fun e => (strip_ends_valid e).2.2) hCycle hDisjoint hMissing
      (strip_cut_edges n).1 (strip_cut_edges n).2
    have he := hh.2 (show cutEdge a n ∈ cut n by simp [cut])
      (show cutEdge b n ∈ cut n by simp [cut]) hab
    exact (StripEdge.horizontal.inj he).1


end F12044i7
