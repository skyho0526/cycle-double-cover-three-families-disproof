module

public import F12044i7.Defs
public import F12044i7.N_G2
public import F12044i7.N_K4

@[expose] public section

open Classical

namespace F12044i7

theorem kept_edges_nonempty {m : StripEdge → Fin 3} (hc : CutRainbow m) :
    ∃ e, kept m e := by
  refine ⟨cutEdge top (-1), ?_⟩
  intro h
  have := hc (-1) h
  have : top = middle := this
  exact (by decide : top ≠ middle) this

theorem kept_degree_two {m : StripEdge → Fin 3} (hv : VertexRainbow m) (r : Row) (i : ℤ) :
    (keptStar m r i).card = 2 := by
  have hinj : Set.InjOn m (star r i : Set StripEdge) := by
    intro a ha b hb hab
    apply hv (vertex r i) ?_ ((strip_incident_iff r i a).2 ha)
      ((strip_incident_iff r i b).2 hb) hab
    exact Set.mem_iUnion.mpr ⟨r, ⟨i, rfl⟩⟩
  have himg : (star r i).image m = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, strip_star_card]
    decide
  have hex : ∃ e ∈ star r i, m e = station m (-1) middle := by
    have : station m (-1) middle ∈ (star r i).image m := by rw [himg]; simp
    simpa only [Finset.mem_image] using this
  obtain ⟨e, he, heq⟩ := hex
  have hone : ((star r i).filter fun e => m e = station m (-1) middle).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨e, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [he, heq], ?_⟩⟩
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact hinj hx'.1 he (hx'.2.trans heq.symm)
  have hsum := Finset.card_filter_add_card_filter_not (s := star r i) (fun e => m e = station m (-1) middle)
  rw [hone, strip_star_card] at hsum
  simp only [keptStar, kept]
  have h : ((star r i).filter fun e => ¬ m e = station m (-1) middle).card = 2 := by omega
  simpa only [ne_eq] using h

theorem kept_rung_and_exits {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (n : ℤ) :
    kept m (.vertical n) ∧
      (∀ j, j = n - 1 ∨ j = n → ∃! e, e ∈ rungSide n j ∧ kept m e) := by
  have ht : untouchedRow n ≠ middle := by
    unfold untouchedRow top bottom middle
    split <;> decide
  have ho : outerRow n ≠ middle := by
    unfold outerRow top bottom middle
    split <;> decide
  have htm : station m (-1) (untouchedRow n) ≠ station m (-1) middle :=
    fun h => ht (hc (-1) h)
  have hom : station m (-1) (outerRow n) ≠ station m (-1) middle :=
    fun h => ho (hc (-1) h)
  obtain ⟨hr, hs⟩ := rung_colour_table hv hc n
  constructor
  · simpa [kept, hr] using htm
  · intro j hj
    have hh := hs j hj
    have hm : ∃ e ∈ rungSide n j, m e = station m (-1) (outerRow n) := by
      have : station m (-1) (outerRow n) ∈ (rungSide n j).image m := by rw [hh]; simp
      simpa only [Finset.mem_image] using this
    obtain ⟨e, he, heq⟩ := hm
    refine ⟨e, ⟨he, by simpa [kept, heq] using hom⟩, ?_⟩
    intro x ⟨hx, hk⟩
    have hxcol : m x = station m (-1) (outerRow n) := by
      have : m x ∈ (rungSide n j).image m := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [hh] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left hk
    have hinj : Set.InjOn m (rungSide n j : Set StripEdge) := by
      intro a ha b hb hab
      have ha' : a = cutEdge middle j ∨ a = cutEdge (outerRow n) j := by simpa [rungSide] using ha
      have hb' : b = cutEdge middle j ∨ b = cutEdge (outerRow n) j := by simpa [rungSide] using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · exact False.elim (ho (hc j hab.symm))
      · exact False.elim (ho (hc j hab))
      · rfl
    exact hinj hx he (hxcol.trans heq.symm)

end F12044i7
