module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_G2
public import F12044i7.N_C1

@[expose] public section

open Classical

namespace F12044i7

lemma aux_C2_row (r : Row) (i j : ℤ) :
    Relation.ReflTransGen (fun x y => x ∈ strip.vertices ∧ y ∈ strip.vertices ∧
      adjacent strip (fun _ => True) x y) (vertex r i) (vertex r j) := by
  have h := row_path ∅ r i j (by simp)
  apply Relation.ReflTransGen.mono (r := fun v w => stripStep ∅ v w ∧ v 1 = w 1) ?_ _ _ h
  intro x y hxy
  rcases hxy.1 with ⟨hx, hy, e, he, he'⟩
  exact ⟨hx.1, hy.1, e, trivial, he'⟩

lemma aux_C2_vertex_mem (r : Row) (i : ℤ) : vertex r i ∈ strip.vertices := by
  simp only [strip, Set.mem_iUnion, railVertices, Set.mem_range]
  exact ⟨r, i, rfl⟩

lemma aux_C2_vertical (n : ℤ) (i : ℤ) (hi : rowX (outerRow n) i = n) :
    Relation.ReflTransGen (fun x y => x ∈ strip.vertices ∧ y ∈ strip.vertices ∧
      adjacent strip (fun _ => True) x y)
      (vertex middle n) (vertex (outerRow n) i) := by
  apply Relation.ReflTransGen.single
  refine ⟨aux_C2_vertex_mem _ _, aux_C2_vertex_mem _ _, StripEdge.vertical n, trivial, Or.inl ?_⟩
  change (point n middle.val, point n (outerRow n).val) = _
  simp only [vertex, hi]
  simp [rowX, middle]

lemma aux_C2_symm {x y : Plane}
    (h : Relation.ReflTransGen (fun x y => x ∈ strip.vertices ∧ y ∈ strip.vertices ∧
      adjacent strip (fun _ => True) x y) x y) :
    Relation.ReflTransGen (fun x y => x ∈ strip.vertices ∧ y ∈ strip.vertices ∧
      adjacent strip (fun _ => True) x y) y x := by
  induction h with
  | refl => exact .refl
  | tail h hxy ih =>
    apply Relation.ReflTransGen.trans _ ih
    apply Relation.ReflTransGen.single
    rcases hxy with ⟨hx, hy, e, he, heq⟩
    exact ⟨hy, hx, e, he, heq.symm⟩

lemma aux_C2_to_middle (r : Row) (i : ℤ) :
    Relation.ReflTransGen (fun x y => x ∈ strip.vertices ∧ y ∈ strip.vertices ∧
      adjacent strip (fun _ => True) x y) (vertex r i) (vertex middle 0) := by
  fin_cases r
  · apply Relation.ReflTransGen.trans (aux_C2_row bottom i 0)
    apply Relation.ReflTransGen.trans (aux_C2_symm (aux_C2_vertical 2 0 (by decide)))
    exact aux_C2_row middle 2 0
  · exact aux_C2_row middle i 0
  · apply Relation.ReflTransGen.trans (aux_C2_row top i 0)
    exact aux_C2_symm (aux_C2_vertical 0 0 (by decide))

theorem strip_connected :
    connectedOn strip strip.vertices (fun _ => True) := by
  intro v hv w hw
  simp only [strip, Set.mem_iUnion, railVertices, Set.mem_range] at hv hw
  rcases hv with ⟨r, i, rfl⟩
  rcases hw with ⟨s, j, rfl⟩
  exact (aux_C2_to_middle r i).trans (aux_C2_symm (aux_C2_to_middle s j))

lemma aux_C2_step_delete (v x y : Plane) (h : stripStep {v} x y) :
    x ∈ strip.vertices \ {v} ∧ y ∈ strip.vertices \ {v} ∧
      adjacent strip (fun e => ¬ incident strip e v) x y := by
  rcases h with ⟨hx, hy, e, he, heq⟩
  refine ⟨hx, hy, e, ?_, heq⟩
  intro hi
  rcases hi with h | h
  · exact he.1 (h ▸ Set.mem_singleton v)
  · exact he.2 (h ▸ Set.mem_singleton v)

lemma aux_C2_row_delete (v : Plane) (r : Row) (i j : ℤ)
    (h : ∀ k ∈ Set.uIcc i j, vertex r k ≠ v) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {v} ∧ y ∈ strip.vertices \ {v} ∧
        adjacent strip (fun e => ¬ incident strip e v) x y)
      (vertex r i) (vertex r j) := by
  have hp := row_path {v} r i j (by simpa using h)
  apply Relation.ReflTransGen.mono (r := fun x y => stripStep {v} x y ∧ x 1 = y 1) ?_ _ _ hp
  intro x y hxy
  exact aux_C2_step_delete v x y hxy.1

lemma aux_C2_delete_symm (v : Plane) {x y : Plane}
    (h : Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {v} ∧ y ∈ strip.vertices \ {v} ∧
        adjacent strip (fun e => ¬ incident strip e v) x y) x y) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {v} ∧ y ∈ strip.vertices \ {v} ∧
        adjacent strip (fun e => ¬ incident strip e v) x y) y x := by
  induction h with
  | refl => exact .refl
  | tail h hxy ih =>
    apply Relation.ReflTransGen.trans _ ih
    apply Relation.ReflTransGen.single
    rcases hxy with ⟨hx, hy, e, he, heq⟩
    exact ⟨hy, hx, e, he, heq.symm⟩

lemma aux_C2_vertical_delete (v : Plane) (n i : ℤ) (hi : rowX (outerRow n) i = n)
    (h₁ : vertex middle n ≠ v) (h₂ : vertex (outerRow n) i ≠ v) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {v} ∧ y ∈ strip.vertices \ {v} ∧
        adjacent strip (fun e => ¬ incident strip e v) x y)
      (vertex middle n) (vertex (outerRow n) i) := by
  apply Relation.ReflTransGen.single
  apply aux_C2_step_delete
  refine ⟨⟨aux_C2_vertex_mem _ _, by simpa using h₁⟩,
    ⟨aux_C2_vertex_mem _ _, by simpa using h₂⟩, StripEdge.vertical n, ?_, Or.inl ?_⟩
  · simp only [avoids, strip, stripEnds, Set.mem_singleton_iff]
    constructor
    · simpa [vertex, rowX, middle] using h₁
    · simpa only [vertex, hi] using h₂
  · change (point n middle.val, point n (outerRow n).val) = _
    simp only [vertex, hi]
    simp [rowX, middle]

lemma aux_C2_different_rows (r s : Row) (i j : ℤ) (h : r ≠ s) :
    vertex r i ≠ vertex s j := by
  intro heq
  have hy := congrFun heq 1
  simp only [vertex, point, Matrix.cons_val_one, Matrix.cons_val_zero] at hy
  have hval : r.val = s.val := by exact_mod_cast hy
  exact h (Fin.ext hval)

lemma aux_C2_row_ne (r : Row) (i j : ℤ) (h : i ≠ j) : vertex r i ≠ vertex r j := by
  intro heq
  have hx := congrFun heq 0
  simp only [vertex, point, Matrix.cons_val_zero] at hx
  have hx' : rowX r i = rowX r j := by exact_mod_cast hx
  exact h ((row_coordinates r).1.injective hx')

lemma aux_C2_row_other (r s : Row) (i j k : ℤ) (h : r ≠ s) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex s k} ∧ y ∈ strip.vertices \ {vertex s k} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex s k)) x y)
      (vertex r i) (vertex r j) := by
  apply aux_C2_row_delete
  intro l hl
  exact aux_C2_different_rows r s l k h

lemma aux_C2_row_same_side (r : Row) (i j k : ℤ)
    (h : (i < k ∧ j < k) ∨ (k < i ∧ k < j)) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex r k} ∧ y ∈ strip.vertices \ {vertex r k} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex r k)) x y)
      (vertex r i) (vertex r j) := by
  apply aux_C2_row_delete
  intro l hl
  apply aux_C2_row_ne
  rcases Set.mem_uIcc.mp hl with hl | hl <;> rcases h with h | h <;> omega

lemma aux_C2_top_column (k : ℤ) :
    outerRow (4 * k) = top ∧ rowX top (2 * k) = 4 * k := by
  simp [outerRow, rowX, top, middle, bottom]

lemma aux_C2_bottom_column (k : ℤ) :
    outerRow (4 * k + 2) = bottom ∧ rowX bottom (2 * k) = 4 * k + 2 := by
  simp [outerRow, rowX, middle, bottom, Int.add_emod]

lemma aux_C2_distinct_column (r s : Row) (i j : ℤ)
    (h : rowX r i ≠ rowX s j) : vertex r i ≠ vertex s j := by
  intro heq
  have hx := congrFun heq 0
  simp only [vertex, point, Matrix.cons_val_zero] at hx
  apply h
  exact_mod_cast hx

lemma aux_C2_vertical_far (r : Row) (j n i : ℤ)
    (hi : rowX (outerRow n) i = n) (hn : n ≠ rowX r j) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex r j} ∧ y ∈ strip.vertices \ {vertex r j} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex r j)) x y)
      (vertex middle n) (vertex (outerRow n) i) := by
  apply aux_C2_vertical_delete _ _ _ hi
  · apply aux_C2_distinct_column
    simpa [rowX, middle] using hn
  · apply aux_C2_distinct_column
    simpa [hi] using hn

lemma aux_C2_connect_other_rows (r : Row) (j n i a b : ℤ)
    (hi : rowX (outerRow n) i = n) (hn : n ≠ rowX r j)
    (hm : middle ≠ r) (ho : outerRow n ≠ r) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex r j} ∧ y ∈ strip.vertices \ {vertex r j} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex r j)) x y)
      (vertex middle a) (vertex (outerRow n) b) := by
  exact (aux_C2_row_other middle r a n j hm).trans
    ((aux_C2_vertical_far r j n i hi hn).trans
      (aux_C2_row_other (outerRow n) r i b j ho))

lemma aux_C2_middle_top (r : Row) (j a b : ℤ)
    (hm : middle ≠ r) (ht : top ≠ r) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex r j} ∧ y ∈ strip.vertices \ {vertex r j} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex r j)) x y)
      (vertex middle a) (vertex top b) := by
  let k := rowX r j + 1
  have h := aux_C2_top_column k
  have hn : 4 * k ≠ rowX r j := by dsimp [k]; omega
  simpa only [h.1] using aux_C2_connect_other_rows r j (4*k) (2*k) a b
    (by simpa only [h.1] using h.2) hn hm (by simpa only [h.1] using ht)

lemma aux_C2_middle_bottom (r : Row) (j a b : ℤ)
    (hm : middle ≠ r) (ht : bottom ≠ r) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex r j} ∧ y ∈ strip.vertices \ {vertex r j} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex r j)) x y)
      (vertex middle a) (vertex bottom b) := by
  let k := rowX r j
  have h := aux_C2_bottom_column k
  have hn : 4 * k + 2 ≠ rowX r j := by dsimp [k]; omega
  simpa only [h.1] using aux_C2_connect_other_rows r j (4*k+2) (2*k) a b
    (by simpa only [h.1] using h.2) hn hm (by simpa only [h.1] using ht)

lemma aux_C2_outer_bridge (i a b : ℤ) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex middle i} ∧ y ∈ strip.vertices \ {vertex middle i} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex middle i)) x y)
      (vertex top a) (vertex bottom b) := by
  let k := -|i| - 1
  have htop := aux_C2_top_column k
  have hbot := aux_C2_bottom_column k
  have hlt : 4*k < i ∧ 4*k+2 < i := by
    dsimp [k]
    have h := neg_abs_le i
    have ha := abs_nonneg i
    omega
  have h1 : 4*k ≠ rowX middle i := by simp [rowX, middle]; omega
  have h2 : 4*k+2 ≠ rowX middle i := by simp [rowX, middle]; omega
  have hp := aux_C2_vertical_far middle i (4*k) (2*k)
    (by simpa only [htop.1] using htop.2) h1
  have hq := aux_C2_vertical_far middle i (4*k+2) (2*k)
    (by simpa only [hbot.1] using hbot.2) h2
  rw [htop.1] at hp
  rw [hbot.1] at hq
  exact (aux_C2_row_other top middle a (2*k) i (by decide)).trans
    ((aux_C2_delete_symm _ hp).trans
      ((aux_C2_row_same_side middle (4*k) (4*k+2) i (Or.inl hlt)).trans
        (hq.trans (aux_C2_row_other bottom middle (2*k) b i (by decide)))))

lemma aux_C2_outer_escape (r : Row) (i j n q a : ℤ)
    (hr : r = outerRow n) (hi : rowX r q = n)
    (hm : middle ≠ r)
    (hside : (j < i ∧ q < i) ∨ (i < j ∧ i < q)) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex r i} ∧ y ∈ strip.vertices \ {vertex r i} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex r i)) x y)
      (vertex r j) (vertex middle a) := by
  have hn : n ≠ rowX r i := by
    rw [← hi]
    apply (row_coordinates r).1.injective.ne
    rcases hside with h | h <;> omega
  have hv := aux_C2_vertical_far r i n q (by simpa [hr] using hi) hn
  rw [← hr] at hv
  exact (aux_C2_row_same_side r j q i hside).trans
    ((aux_C2_delete_symm _ hv).trans (aux_C2_row_other middle r n a i hm))

-- Both indices of the top rung lie on the same side of the deletion as j.
-- The bottom rung in the same block also uses outer index 2 * k.
lemma aux_C2_rung_on_side (i j : ℤ) (hne : j ≠ i) :
    ∃ k : ℤ, ((j < i ∧ 2 * k < i) ∨ (i < j ∧ i < 2 * k)) ∧
      ((j < i ∧ 4 * k < i) ∨ (i < j ∧ i < 4 * k)) := by
  have hnonneg := abs_nonneg i
  by_cases h : j < i
  · have hleft := neg_abs_le i
    exact ⟨-|i| - 1, Or.inl ⟨h, by omega⟩, Or.inl ⟨h, by omega⟩⟩
  · have hright := le_abs_self i
    have hij : i < j := by omega
    exact ⟨|i| + 1, Or.inr ⟨hij, by omega⟩, Or.inr ⟨hij, by omega⟩⟩

lemma aux_C2_leave_deleted_row (r : Row) (i j : ℤ) (hne : j ≠ i) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex r i} ∧ y ∈ strip.vertices \ {vertex r i} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex r i)) x y)
      (vertex r j) (vertex (if r = middle then top else middle) 0) := by
  obtain ⟨k, houter, hmiddle⟩ := aux_C2_rung_on_side i j hne
  fin_cases r
  · obtain ⟨hr, hx⟩ := aux_C2_bottom_column k
    exact aux_C2_outer_escape bottom i j (4 * k + 2) (2 * k) 0 hr.symm hx
      (by decide) houter
  · obtain ⟨hr, hx⟩ := aux_C2_top_column k
    have hn : 4 * k ≠ rowX middle i := by
      change 4 * k ≠ i
      rcases hmiddle with h | h <;> omega
    have hp := aux_C2_vertical_far middle i (4 * k) (2 * k) (by rwa [hr]) hn
    rw [hr] at hp
    exact (aux_C2_row_same_side middle j (4 * k) i hmiddle).trans
      (hp.trans (aux_C2_row_other top middle (2 * k) 0 i (by decide)))
  · obtain ⟨hr, hx⟩ := aux_C2_top_column k
    exact aux_C2_outer_escape top i j (4 * k) (2 * k) 0 hr.symm hx (by decide) houter

-- Use the middle rail as the common destination whenever it is intact.
lemma aux_C2_to_anchor (r s : Row) (i j : ℤ) (h : vertex s j ≠ vertex r i) :
    Relation.ReflTransGen
      (fun x y => x ∈ strip.vertices \ {vertex r i} ∧ y ∈ strip.vertices \ {vertex r i} ∧
        adjacent strip (fun e => ¬ incident strip e (vertex r i)) x y)
      (vertex s j) (vertex (if r = middle then top else middle) 0) := by
  by_cases hrs : s = r
  · subst s
    exact aux_C2_leave_deleted_row r i j (fun heq => h (congrArg (vertex r) heq))
  fin_cases r <;> fin_cases s <;> try exact (hrs rfl).elim
  · exact aux_C2_row_other middle bottom j 0 i (by decide)
  · exact aux_C2_delete_symm _ (aux_C2_middle_top bottom i 0 j (by decide) (by decide))
  · exact aux_C2_delete_symm _ (aux_C2_outer_bridge i 0 j)
  · exact aux_C2_row_other top middle j 0 i (by decide)
  · exact aux_C2_delete_symm _ (aux_C2_middle_bottom top i 0 j (by decide) (by decide))
  · exact aux_C2_row_other middle top j 0 i (by decide)

theorem strip_connected_delete (v : Plane) (hv : v ∈ strip.vertices) :
    connectedOn strip (strip.vertices \ {v}) (fun e => ¬ incident strip e v) := by
  intro x hx y hy
  have hxv := hx.1
  have hyv := hy.1
  simp only [strip, Set.mem_iUnion, railVertices, Set.mem_range] at hv hxv hyv
  rcases hv with ⟨r, i, rfl⟩
  rcases hxv with ⟨s, j, rfl⟩
  rcases hyv with ⟨t, k, rfl⟩
  exact (aux_C2_to_anchor r s i j (by simpa only [Set.mem_singleton_iff] using hx.2)).trans
    (aux_C2_delete_symm _
      (aux_C2_to_anchor r t i k (by simpa only [Set.mem_singleton_iff] using hy.2)))

end F12044i7
