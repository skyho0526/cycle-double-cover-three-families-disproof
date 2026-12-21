module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_G2
public import F12044i7.N_G3

@[expose] public section

open Classical
open scoped Topology

namespace F12044i7

theorem strip_no_accumulation : noAccumulation strip := by
  intro p
  obtain ⟨b : ℤ, hb⟩ := exists_int_gt (p 0 + 5)
  obtain ⟨a : ℤ, ha⟩ := exists_int_lt (p 0 - 5)
  let U : Set Plane := {q | p 0 - 1 < q 0 ∧ q 0 < p 0 + 1}
  have hU : U ∈ 𝓝 p := by
    apply IsOpen.mem_nhds
    · exact isOpen_Ioo.preimage (continuous_apply 0)
    · simp [U]
  refine ⟨U, hU, ?_⟩
  let S : Set StripEdge := (⋃ r : Row, (fun i : ℤ => StripEdge.horizontal r i) ''
    Set.Icc (leftIndex r a - 1) (leftIndex r b)) ∪
    (StripEdge.vertical '' Set.Icc a b)
  have hS : S.Finite := by
    apply Set.Finite.union
    · exact Set.finite_iUnion fun r => (Set.finite_Icc _ _).image _
    · exact (Set.finite_Icc _ _).image _
  apply hS.subset
  intro e he
  obtain ⟨q, hq, hqU⟩ := he
  rw [strip_edge_image] at hq
  have hx := hq 0
  change q ∈ U at hqU
  have hqu : p 0 - 1 < q 0 ∧ q 0 < p 0 + 1 := hqU
  cases e with
  | vertical n =>
    have hn : q 0 = (n : ℝ) := by
      simpa [edgeBox, strip, stripEnds, point, Set.uIcc_of_le] using hx
    have hna : a ≤ n := by exact_mod_cast (show (a : ℝ) ≤ (n : ℝ) by linarith)
    have hnb : n ≤ b := by exact_mod_cast (show (n : ℝ) ≤ (b : ℝ) by linarith)
    exact Or.inr ⟨n, ⟨hna, hnb⟩, rfl⟩
  | horizontal r i =>
    have hmono := (row_coordinates r).1
    have hw := (row_coordinates r).2 i
    have hle : (rowX r i : ℝ) ≤ (rowX r (i + 1) : ℝ) := by exact_mod_cast (hmono (by omega : i < i + 1)).le
    have hx' : (rowX r i : ℝ) ≤ q 0 ∧ q 0 ≤ (rowX r (i + 1) : ℝ) := by
      simpa [edgeBox, strip, stripEnds, vertex, point, Set.uIcc_of_le hle] using hx
    have hxa : a < rowX r i := by
      have : (a : ℝ) < (rowX r i : ℝ) := by
        have hw' : (rowX r (i + 1) : ℝ) - (rowX r i : ℝ) ≤ 3 := by exact_mod_cast hw.2
        linarith
      exact_mod_cast this
    have hxb : rowX r i ≤ b := by exact_mod_cast (show (rowX r i : ℝ) ≤ (b : ℝ) by linarith)
    have hi₁ : leftIndex r a - 1 ≤ i := by
      have h := (left_index_bounds r a).1
      by_contra hn
      have hm := hmono (show i < leftIndex r a by omega)
      omega
    have hi₂ : i ≤ leftIndex r b := by
      have h := (left_index_bounds r b).2
      by_contra hn
      have hm := hmono.monotone (show leftIndex r b + 1 ≤ i by omega)
      omega
    exact Or.inl (Set.mem_iUnion.mpr ⟨r, i, ⟨hi₁, hi₂⟩, rfl⟩)

end F12044i7
