module

public import F12044i7.Defs

@[expose] public section

open Classical

namespace F12044i7

theorem exists_missing_colour {E I : Type} (C : I → Finset E) (colour : I → Fin 3)
    (hTwo : ∀ e, ∃ s : Finset I, (∀ i, i ∈ s ↔ e ∈ C i) ∧ s.card = 2)
    (hDisjoint : ∀ i j, i ≠ j → colour i = colour j → Disjoint (C i) (C j)) :
    ∃ m : E → Fin 3, ∀ e c, Uses C colour e c ↔ m e ≠ c := by
  classical
  have h : ∀ e, ∃ m : Fin 3, ∀ c, Uses C colour e c ↔ m ≠ c := by
    intro e
    obtain ⟨s, hs, hc⟩ := hTwo e
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
    have hi : e ∈ C i := (hs i).mp (by simp)
    have hj : e ∈ C j := (hs j).mp (by simp)
    have hcol : colour i ≠ colour j := by
      intro heq
      exact (Finset.disjoint_left.mp (hDisjoint i j hij heq) hi hj)
    have hu : ∀ c, Uses C colour e c ↔ colour i = c ∨ colour j = c := by
      intro c
      constructor
      · rintro ⟨k, hk, he⟩
        have : k = i ∨ k = j := by simpa using (hs k).mpr he
        rcases this with rfl | rfl <;> simp_all
      · rintro (h | h)
        · exact ⟨i, h, hi⟩
        · exact ⟨j, h, hj⟩
    generalize hci : colour i = a at *
    generalize hcj : colour j = b at *
    fin_cases a <;> fin_cases b <;> simp_all <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  choose m hm using h
  exact ⟨m, hm⟩

end F12044i7
