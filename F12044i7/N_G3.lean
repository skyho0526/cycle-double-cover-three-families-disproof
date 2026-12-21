module

public import F12044i7.Defs
public import F12044i7.N_G2

@[expose] public section

open Classical

namespace F12044i7

theorem strip_arc_properties (e : StripEdge) :
    Continuous (strip.arc e) ∧ Function.Injective (strip.arc e) ∧
      strip.arc e ⟨0, by norm_num⟩ = (strip.ends e).1 ∧
      strip.arc e ⟨1, by norm_num⟩ = (strip.ends e).2 := by
  have hd : (strip.ends e).1 ≠ (strip.ends e).2 := (strip_ends_valid e).2.2
  have hc : Continuous (strip.arc e) := by
    apply continuous_pi
    intro j
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro s t h
    apply Subtype.ext
    by_contra hn
    have he : (strip.ends e).1 = (strip.ends e).2 := by
      funext j
      have hj := congrFun h j
      change (1 - (s : ℝ)) * (strip.ends e).1 j + (s : ℝ) * (strip.ends e).2 j =
        (1 - (t : ℝ)) * (strip.ends e).1 j + (t : ℝ) * (strip.ends e).2 j at hj
      have hz : ((s : ℝ) - (t : ℝ)) * ((strip.ends e).1 j - (strip.ends e).2 j) = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn))
    exact hd he
  · funext j
    simp [strip]
  · funext j
    simp [strip]

lemma aux_G3_box (a b p : Plane) (h : a 0 = b 0 ∨ a 1 = b 1)
    (hp : ∀ j, p j ∈ Set.uIcc (a j) (b j)) :
    ∃ t : Interval, ∀ j, p j = (1 - t.val) * a j + t.val * b j := by
  rcases h with h | h
  · have hx := hp 1
    rw [← segment_eq_uIcc] at hx
    rcases hx with ⟨u, v, hu, hv, huv, hvp⟩
    have h0 := hp 0
    rw [← h, Set.uIcc_self] at h0
    have h0 : p 0 = a 0 := Set.mem_singleton_iff.mp h0
    refine ⟨⟨v, hv, by linarith⟩, ?_⟩
    have huval : u = 1 - v := by linarith
    subst u
    intro j
    fin_cases j <;> simp_all <;> nlinarith
  · have hx := hp 0
    rw [← segment_eq_uIcc] at hx
    rcases hx with ⟨u, v, hu, hv, huv, hvp⟩
    have h1 := hp 1
    rw [← h, Set.uIcc_self] at h1
    have h1 : p 1 = a 1 := Set.mem_singleton_iff.mp h1
    refine ⟨⟨v, hv, by linarith⟩, ?_⟩
    have huval : u = 1 - v := by linarith
    subst u
    intro j
    fin_cases j <;> simp_all <;> nlinarith

theorem strip_edge_image (e : StripEdge) : edgeImage strip e = edgeBox e := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    intro j
    rw [← segment_eq_uIcc]
    exact ⟨1 - t.val, t.val, by linarith [t.property.2], t.property.1, by ring, rfl⟩
  · intro hp
    have haxis : (strip.ends e).1 0 = (strip.ends e).2 0 ∨
        (strip.ends e).1 1 = (strip.ends e).2 1 := by
      cases e with
      | horizontal r i => right; simp [strip, stripEnds, vertex, point]
      | vertical n => left; simp [strip, stripEnds, point]
    obtain ⟨t, ht⟩ := aux_G3_box _ _ p haxis hp
    refine ⟨t, ?_⟩
    funext j
    exact (ht j).symm

end F12044i7
