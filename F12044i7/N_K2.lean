module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_G2

@[expose] public section

open Classical

namespace F12044i7

theorem rung_stars (n : ℤ) (r : Row) (hr : r = middle ∨ r = outerRow n) :
    (∀ e, incident strip e (point n r.val) ↔
      e ∈ ({cutEdge r (n - 1), cutEdge r n, .vertical n} : Finset StripEdge)) ∧
      ((strip.ends (cutEdge r (n - 1))).2 = point n r.val) ∧
      ((strip.ends (cutEdge r n)).1 = point n r.val) := by
  obtain ⟨i, hi⟩ := (row_vertex_columns r n).2 hr
  subst n
  have hl := left_index_at_vertex r i
  simp only [cutEdge, hl.1, hl.2]
  constructor
  · intro e
    simpa [vertex, star] using (strip_incident_iff r i e)
  · constructor <;> simp [strip, stripEnds, vertex]

theorem untouched_cut_edge (n : ℤ) :
    cutEdge (untouchedRow n) (n - 1) = cutEdge (untouchedRow n) n := by
  simp only [cutEdge, StripEdge.horizontal.injEq, untouchedRow, leftIndex,
    middle, bottom, top]
  split <;> simp_all <;> omega

private theorem aux_K2_colours (a b c d e g : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hde : d ≠ e) (hdc : d ≠ c) (hec : e ≠ c)
    (had : a ≠ d) (hbe : b ≠ e)
    (hag : a ≠ g) (hdg : d ≠ g)
    (hbg : b ≠ g) (heg : e ≠ g) : d = b ∧ e = a ∧ g = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases g <;> simp_all

theorem rung_colour_swap {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (n : ℤ) :
    station m n = station m (n - 1) ∘ Equiv.swap middle (outerRow n) ∧
      m (.vertical n) = station m (n - 1) (untouchedRow n) := by
  have hne (r : Row) (hr : r = middle ∨ r = outerRow n) :
      station m (n - 1) r ≠ station m n r ∧
      station m (n - 1) r ≠ m (.vertical n) ∧
      station m n r ≠ m (.vertical n) := by
    obtain ⟨i, hi⟩ := (row_vertex_columns r n).2 hr
    have hl := left_index_at_vertex r i
    rw [hi] at hl
    have hidx : leftIndex r (n - 1) ≠ leftIndex r n := by omega
    have hvtx : point n r.val ∈ strip.vertices := by
      have : vertex r i ∈ strip.vertices := by
        simp [strip, railVertices]
      simpa [vertex, hi] using this
    have h := hv (point n r.val) hvtx
    have hs := (rung_stars n r hr).1
    have ha : incident strip (cutEdge r (n - 1)) (point n r.val) := by rw [hs]; simp
    have hb : incident strip (cutEdge r n) (point n r.val) := by rw [hs]; simp
    have hc' : incident strip (.vertical n) (point n r.val) := by rw [hs]; simp
    constructor
    · intro he
      have := h ha hb he
      exact hidx (by simpa [cutEdge] using this)
    constructor
    · intro he
      have := h ha hc' he
      cases this
    · intro he
      have := h hb hc' he
      cases this
  have hm := hne middle (Or.inl rfl)
  have ho := hne (outerRow n) (Or.inr rfl)
  have hu := untouched_cut_edge n
  have hfix : station m n (untouchedRow n) = station m (n - 1) (untouchedRow n) := by
    simp [station, hu]
  have hleft := hc (n - 1)
  have hright := hc n
  have hdist (k : ℤ) (r s : Row) (h : r ≠ s) : station m k r ≠ station m k s :=
    fun eq => h ((hc k) eq)
  by_cases hn : n % 4 < 2
  · have hor : outerRow n = top := by simp [outerRow, hn]
    have hut : untouchedRow n = bottom := by simp [untouchedRow, hn]
    rw [hor] at ho
    rw [hut] at hfix
    have h := aux_K2_colours (station m (n-1) middle) (station m (n-1) top)
      (station m (n-1) bottom) (station m n middle) (station m n top) (m (.vertical n))
      (hdist _ _ _ (by decide)) (hdist _ _ _ (by decide)) (hdist _ _ _ (by decide))
      (hdist _ _ _ (by decide)) (by rw [← hfix]; exact hdist _ _ _ (by decide))
      (by rw [← hfix]; exact hdist _ _ _ (by decide)) hm.1 ho.1 hm.2.1 hm.2.2 ho.2.1 ho.2.2
    constructor
    · funext r
      fin_cases r <;> simp_all [middle, top, bottom, Function.comp_def, Equiv.swap_apply_def]
    · simpa [hut] using h.2.2
  · have hor : outerRow n = bottom := by simp [outerRow, hn]
    have hut : untouchedRow n = top := by simp [untouchedRow, hn]
    rw [hor] at ho
    rw [hut] at hfix
    have h := aux_K2_colours (station m (n-1) middle) (station m (n-1) bottom)
      (station m (n-1) top) (station m n middle) (station m n bottom) (m (.vertical n))
      (hdist _ _ _ (by decide)) (hdist _ _ _ (by decide)) (hdist _ _ _ (by decide))
      (hdist _ _ _ (by decide)) (by rw [← hfix]; exact hdist _ _ _ (by decide))
      (by rw [← hfix]; exact hdist _ _ _ (by decide)) hm.1 ho.1 hm.2.1 hm.2.2 ho.2.1 ho.2.2
    constructor
    · funext r
      fin_cases r <;> simp_all [middle, top, bottom, Function.comp_def, Equiv.swap_apply_def]
    · simpa [hut] using h.2.2

end F12044i7
