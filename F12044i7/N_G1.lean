module

public import F12044i7.Defs

@[expose] public section

open Classical

namespace F12044i7

-- G1
theorem row_coordinates (r : Row) :
    StrictMono (rowX r) ∧ (∀ i, 1 ≤ rowX r (i + 1) - rowX r i ∧
      rowX r (i + 1) - rowX r i ≤ 3) := by
  have h : ∀ i, 1 ≤ rowX r (i + 1) - rowX r i ∧ rowX r (i + 1) - rowX r i ≤ 3 := by
    intro i
    fin_cases r <;> simp [rowX, middle, bottom] <;> omega
  exact ⟨strictMono_int_of_lt_succ (fun i => by have := h i; omega), h⟩

theorem left_index_bounds (r : Row) (n : ℤ) :
    rowX r (leftIndex r n) ≤ n ∧ n < rowX r (leftIndex r n + 1) := by
  fin_cases r <;> simp [rowX, leftIndex, middle, bottom] <;> omega

theorem left_index_at_vertex (r : Row) (i : ℤ) :
    leftIndex r (rowX r i) = i ∧ leftIndex r (rowX r i - 1) = i - 1 := by
  fin_cases r <;> simp [rowX, leftIndex, middle, bottom] <;> omega

theorem row_vertex_columns (r : Row) (n : ℤ) :
    HasVertexAt r n ↔ r = middle ∨ r = outerRow n := by
  fin_cases r <;> simp [HasVertexAt, rowX, middle, bottom, top, outerRow]
  · constructor
    · rintro ⟨i, hi⟩
      omega
    · intro h
      refine ⟨2 * ((n - 2) / 4) + (n - 2) % 4, ?_⟩
      omega
  · constructor
    · rintro ⟨i, hi⟩
      omega
    · intro h
      refine ⟨2 * (n / 4) + n % 4, ?_⟩
      omega

end F12044i7
