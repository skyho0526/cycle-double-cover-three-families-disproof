module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_G2
public import F12044i7.N_G3

@[expose] public section

open Classical

namespace F12044i7

lemma aux_G4_row_between (r : Row) (i j : ℤ)
    (h₁ : rowX r i ≤ rowX r j) (h₂ : rowX r j ≤ rowX r (i + 1)) :
    j = i ∨ j = i + 1 := by
  have hm := (row_coordinates r).1
  have a : i ≤ j := (hm.le_iff_le).mp h₁
  have b : j ≤ i + 1 := (hm.le_iff_le).mp h₂
  omega

lemma aux_G4_horizontal_overlap (r : Row) (i j : ℤ) (x : ℝ)
    (hij : i ≠ j)
    (hi : (rowX r i : ℝ) ≤ x ∧ x ≤ (rowX r (i + 1) : ℝ))
    (hj : (rowX r j : ℝ) ≤ x ∧ x ≤ (rowX r (j + 1) : ℝ)) :
    (x = rowX r i ∨ x = rowX r (i + 1)) ∧
    (x = rowX r j ∨ x = rowX r (j + 1)) := by
  have hm := (row_coordinates r).1
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : i + 1 ≤ j := by omega
    have hr : (rowX r (i + 1) : ℝ) ≤ rowX r j := by
      exact_mod_cast hm.monotone hle
    constructor <;> [right; left] <;> linarith
  · have hle : j + 1 ≤ i := by omega
    have hr : (rowX r (j + 1) : ℝ) ≤ rowX r i := by
      exact_mod_cast hm.monotone hle
    constructor <;> [left; right] <;> linarith

lemma aux_G4_horizontal_box (r : Row) (i : ℤ) (p : Plane)
    (hp : p ∈ edgeBox (.horizontal r i)) :
    (rowX r i : ℝ) ≤ p 0 ∧ p 0 ≤ rowX r (i + 1) ∧ p 1 = r.val := by
  have hx := hp 0
  have hy := hp 1
  have h : (rowX r i : ℝ) ≤ rowX r (i + 1) := by
    exact_mod_cast (row_coordinates r).1.monotone (show i ≤ i + 1 by omega)
  simp only [edgeBox, strip, stripEnds, vertex, point, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] at hx hy
  rw [Set.uIcc_of_le h] at hx
  exact ⟨hx.1, hx.2, by simpa using hy⟩

lemma aux_G4_vertex_incident : ∀ e v, v ∈ strip.vertices → v ∈ edgeImage strip e → incident strip e v := by
  intro e v hv hp
  rw [strip_edge_image] at hp
  rcases Set.mem_iUnion.mp hv with ⟨r, i, rfl⟩
  cases e with
  | horizontal s j =>
    have h := aux_G4_horizontal_box s j (vertex r i) hp
    have hrs : r = s := by
      apply Fin.ext
      have hval : (r.val : ℝ) = s.val := by simpa [vertex, point] using h.2.2
      exact_mod_cast hval
    subst s
    have h₁ : rowX r j ≤ rowX r i := by
      exact_mod_cast (show (rowX r j : ℝ) ≤ (rowX r i : ℝ) by simpa [vertex, point] using h.1)
    have h₂ : rowX r i ≤ rowX r (j + 1) := by
      exact_mod_cast (show (rowX r i : ℝ) ≤ (rowX r (j + 1) : ℝ) by simpa [vertex, point] using h.2.1)
    rcases aux_G4_row_between r j i h₁ h₂ with h | h <;> subst i <;>
      simp [incident, strip, stripEnds]
  | vertical n =>
    rw [strip_incident_iff]
    have hx := hp 0
    simp [edgeBox, strip, stripEnds, point, vertex] at hx
    have hn : rowX r i = n := by exact_mod_cast hx
    simp [star, hn]
      

lemma aux_G4_mixed_vertex (r : Row) (i n : ℤ) (p : Plane)
    (hh : p ∈ edgeBox (.horizontal r i)) (hv : p ∈ edgeBox (.vertical n)) :
    p ∈ strip.vertices := by
  have hy := (aux_G4_horizontal_box r i p hh).2.2
  have hx := hv 0
  have hz := hv 1
  simp [strip, stripEnds, point] at hx hz
  have hr : r = middle ∨ r = outerRow n := by
    fin_cases r <;> simp [middle, outerRow, top, bottom] at * <;> split_ifs at * <;> norm_num at * <;> linarith
  obtain ⟨j, hj⟩ := (row_vertex_columns r n).2 hr
  have hp : p = vertex r j := by
    funext k
    fin_cases k <;> simp_all [vertex, point]
  rw [hp]
  exact (strip_ends_valid (.horizontal r j)).1

theorem strip_plane_drawing : planeDrawing strip := by
  refine ⟨?_, aux_G4_vertex_incident, ?_⟩
  · intro e
    exact ⟨(strip_ends_valid e).1, (strip_ends_valid e).2.1,
      (strip_ends_valid e).2.2, strip_arc_properties e⟩
  · intro e f p hef he hf
    rw [strip_edge_image] at he hf
    cases e with
    | vertical n =>
      cases f with
      | vertical m =>
        have hn := he 0
        have hm := hf 0
        simp [strip, stripEnds, point] at hn hm
        have : n = m := by exact_mod_cast hn.symm.trans hm
        subst m
        exact (hef rfl).elim
      | horizontal r i =>
        have hp := aux_G4_mixed_vertex r i n p hf he
        exact ⟨aux_G4_vertex_incident _ _ hp (by rwa [strip_edge_image]),
          aux_G4_vertex_incident _ _ hp (by rwa [strip_edge_image])⟩
    | horizontal r i =>
      cases f with
      | vertical n =>
        have hp := aux_G4_mixed_vertex r i n p he hf
        exact ⟨aux_G4_vertex_incident _ _ hp (by rwa [strip_edge_image]),
          aux_G4_vertex_incident _ _ hp (by rwa [strip_edge_image])⟩
      | horizontal s j =>
        have hi := aux_G4_horizontal_box r i p he
        have hj := aux_G4_horizontal_box s j p hf
        have hrs : r = s := by
          apply Fin.ext
          have hval : (r.val : ℝ) = s.val := hi.2.2.symm.trans hj.2.2
          exact_mod_cast hval
        subst s
        have hij : i ≠ j := by
          intro h
          subst j
          exact hef rfl
        have hx := aux_G4_horizontal_overlap r i j (p 0) hij ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩
        have hp : p ∈ strip.vertices := by
          rcases hx.1 with hx | hx
          · have hp : p = vertex r i := by
              funext k
              fin_cases k <;> simp_all [vertex, point]
            rw [hp]
            exact (strip_ends_valid (.horizontal r i)).1
          · have hp : p = vertex r (i + 1) := by
              funext k
              fin_cases k <;> simp_all [vertex, point]
            rw [hp]
            exact (strip_ends_valid (.horizontal r i)).2.1
        exact ⟨aux_G4_vertex_incident _ _ hp (by rwa [strip_edge_image]),
          aux_G4_vertex_incident _ _ hp (by rwa [strip_edge_image])⟩

end F12044i7
