module

public import F12044i7.Defs
public import F12044i7.N_G2

@[expose] public section

open Classical

namespace F12044i7

lemma aux_C1_step (b : Set Plane) (r : Row) (k : ℤ)
    (h₁ : vertex r k ∉ b) (h₂ : vertex r (k + 1) ∉ b) :
    stripStep b (vertex r k) (vertex r (k + 1)) ∧
      vertex r k 1 = vertex r (k + 1) 1 := by
  have hv₁ : vertex r k ∈ strip.vertices := by
    change vertex r k ∈ ⋃ r, railVertices r
    exact Set.mem_iUnion.mpr ⟨r, ⟨k, rfl⟩⟩
  have hv₂ : vertex r (k + 1) ∈ strip.vertices := by
    change vertex r (k + 1) ∈ ⋃ r, railVertices r
    exact Set.mem_iUnion.mpr ⟨r, ⟨k + 1, rfl⟩⟩
  refine ⟨⟨⟨hv₁, h₁⟩, ⟨hv₂, h₂⟩, ?_⟩, ?_⟩
  · exact ⟨.horizontal r k, ⟨h₁, h₂⟩, Or.inl rfl⟩
  · simp [vertex, point]

lemma aux_C1_forward (b : Set Plane) (r : Row) (i : ℤ) (n : ℕ)
    (h : ∀ k, i ≤ k → k ≤ i + (n : ℤ) → vertex r k ∉ b) :
    Relation.ReflTransGen (fun v w => stripStep b v w ∧ v 1 = w 1)
      (vertex r i) (vertex r (i + n)) := by
  induction n with
  | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (fun v w => stripStep b v w ∧ v 1 = w 1) (vertex r i) (vertex r i))
  | succ n ih =>
    have hp := ih (by intro k hk hk'; apply h k hk; omega)
    have hs := aux_C1_step b r (i + n) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    simpa [Nat.cast_succ, add_assoc] using hp.tail hs

lemma aux_C1_reverse (b : Set Plane) {v w : Plane}
    (h : stripStep b v w ∧ v 1 = w 1) : stripStep b w v ∧ w 1 = v 1 := by
  rcases h with ⟨⟨hv, hw, e, he, heq⟩, hy⟩
  exact ⟨⟨hw, hv, e, he, heq.elim Or.inr Or.inl⟩, hy.symm⟩

theorem row_path (banned : Set Plane) (r : Row) (i j : ℤ)
    (h : ∀ k ∈ Set.uIcc i j, vertex r k ∉ banned) :
    Relation.ReflTransGen (fun v w => stripStep banned v w ∧ v 1 = w 1)
      (vertex r i) (vertex r j) := by
  rcases le_total i j with hij | hji
  · have hh : ∀ k, i ≤ k → k ≤ j → vertex r k ∉ banned := by
      intro k a b
      apply h k
      simp [Set.uIcc_of_le hij, a, b]
    have hp := aux_C1_forward banned r i (Int.toNat (j-i)) (by
      intro k a b
      apply hh k a
      have : (↑(Int.toNat (j-i)) : ℤ) = j-i := Int.toNat_of_nonneg (by omega)
      omega)
    have : i + (↑(Int.toNat (j-i)) : ℤ) = j := by rw [Int.toNat_of_nonneg (by omega)]; omega
    rw [this] at hp
    exact hp
  · have hh : ∀ k, j ≤ k → k ≤ i → vertex r k ∉ banned := by
      intro k a b
      apply h k
      simp [Set.uIcc_of_ge hji, a, b]
    have hp := aux_C1_forward banned r j (Int.toNat (i-j)) (by
      intro k a b
      apply hh k a
      have : (↑(Int.toNat (i-j)) : ℤ) = i-j := Int.toNat_of_nonneg (by omega)
      omega)
    have he : j + (↑(Int.toNat (i-j)) : ℤ) = i := by rw [Int.toNat_of_nonneg (by omega)]; omega
    rw [he] at hp
    exact Relation.ReflTransGen.mono (fun _ _ hab => aux_C1_reverse banned hab) _ _ hp.swap

end F12044i7
