module

public import F12044i7.Defs
public import F12044i7.N_K2
public import F12044i7.N_K3

@[expose] public section

open Classical

namespace F12044i7

theorem rung_colour_table {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (n : ℤ) :
    m (.vertical n) = station m (-1) (untouchedRow n) ∧
      (∀ j, j = n - 1 ∨ j = n →
        (rungSide n j).image m = {station m (-1) middle, station m (-1) (outerRow n)}) := by
  have hp := station_period hv hc (n / 4)
  have hm := station_period hv hc (n / 4 + 1)
  have hs := rung_colour_swap hv hc n
  have hmod : 0 ≤ n % 4 ∧ n % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hn : n = 4 * (n / 4) + n % 4 := by omega
  have cases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases cases with h | h | h | h
  all_goals
    have he : n = 4 * (n / 4) + n % 4 := hn
    rw [h] at he
    generalize hk : n / 4 = k at *
    subst n
  all_goals
    rcases hs with ⟨hs, ht⟩
    constructor <;> try (intro j hj; rcases hj with rfl | rfl)
  all_goals
    try simp only [rungSide, Finset.image_insert, Finset.image_singleton, show ∀ r j, m (cutEdge r j) = station m j r from fun _ _ => rfl] 
  all_goals
    have hn3 : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
    rw [hn3] at hm
    simp only [add_zero, add_sub_cancel_right, show 4 * k + 2 - 1 = 4 * k + 1 by omega, show 4 * k + 3 - 1 = 4 * k + 2 by omega] at *
    simp [outerRow, untouchedRow, h, middle, top, bottom, Function.comp_def,
      Equiv.swap_apply_def, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hm.1, Finset.insert_comm] at *
  all_goals first | assumption | exact Finset.pair_comm _ _

end F12044i7
