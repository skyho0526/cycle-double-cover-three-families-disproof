module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_G2
public import F12044i7.N_K2
public import F12044i7.N_H1

@[expose] public section

open Classical

namespace F12044i7

lemma aux_H2_even_two {α : Type} [DecidableEq α] (A B : Finset α)
    (hs : A ⊆ B) (hb : B.card = 2) (he : Even A.card) (hn : A.Nonempty) : A = B := by
  apply Finset.eq_of_subset_of_card_le hs
  have hle := Finset.card_le_card hs
  have hp := Finset.card_pos.mpr hn
  obtain ⟨k, hk⟩ := he
  omega

lemma aux_H2_forced {m : StripEdge → Fin 3} (hv : VertexRainbow m)
    (F : Finset StripEdge) (hF : cycle strip F) (hSub : ∀ e ∈ F, kept m e)
    (r : Row) (i : ℤ) (e : StripEdge) (he : e ∈ F)
    (hi : incident strip e (vertex r i)) :
    ∀ f ∈ keptStar m r i, f ∈ F := by
  have hs : F.filter (fun e => incident strip e (vertex r i)) ⊆ keptStar m r i := by
    intro f hf
    simp only [Finset.mem_filter] at hf
    change f ∈ (star r i).filter (kept m)
    apply Finset.mem_filter.mpr
    exact ⟨(strip_incident_iff r i f).1 hf.2, hSub f hf.1⟩
  have hn : (F.filter (fun e => incident strip e (vertex r i))).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨he, hi⟩⟩
  have hEq := aux_H2_even_two _ _ hs (kept_degree_two hv r i) (hF.2 _) hn
  intro f hf
  have : f ∈ F.filter (fun e => incident strip e (vertex r i)) := hEq.symm ▸ hf
  exact (Finset.mem_filter.mp this).1

lemma aux_H2_force_rung {m : StripEdge → Fin 3} (hv : VertexRainbow m)
    (hc : CutRainbow m) (F : Finset StripEdge) (hF : cycle strip F)
    (hSub : ∀ e ∈ F, kept m e) (r : Row) (i : ℤ) (e : StripEdge)
    (he : e ∈ F) (hi : incident strip e (vertex r i)) :
    StripEdge.vertical (rowX r i) ∈ F := by
  apply aux_H2_forced hv F hF hSub r i e he hi
  apply Finset.mem_filter.mpr
  exact ⟨by simp [star], (kept_rung_and_exits hv hc _).1⟩

lemma aux_H2_vertical_forces {m : StripEdge → Fin 3} (hv : VertexRainbow m)
    (F : Finset StripEdge) (hF : cycle strip F) (hSub : ∀ e ∈ F, kept m e)
    (n : ℤ) (hn : StripEdge.vertical n ∈ F) (r : Row)
    (hr : r = middle ∨ r = outerRow n) (f : StripEdge)
    (hf : incident strip f (point n r.val)) (hk : kept m f) : f ∈ F := by
  obtain ⟨i, hi⟩ := (row_vertex_columns r n).2 hr
  have hvtx : vertex r i = point n r.val := by simp [vertex, hi]
  have hinc : incident strip (.vertical n) (vertex r i) := by
    rw [hvtx]
    apply ((rung_stars n r hr).1 _).2
    simp
  apply aux_H2_forced hv F hF hSub r i (.vertical n) hn hinc f
  apply Finset.mem_filter.mpr
  exact ⟨(strip_incident_iff r i f).1 (hvtx ▸ hf), hk⟩

lemma aux_H2_next {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (F : Finset StripEdge) (hF : cycle strip F) (hSub : ∀ e ∈ F, kept m e)
    (n : ℤ) (hn : StripEdge.vertical n ∈ F) :
    ∃ k, n < k ∧ StripEdge.vertical k ∈ F := by
  obtain ⟨e, ⟨he, hk⟩, _⟩ := (kept_rung_and_exits hv hc n).2 n (Or.inr rfl)
  have he' : e = cutEdge middle n ∨ e = cutEdge (outerRow n) n := by
    simpa [rungSide] using he
  obtain ⟨r, hr, er⟩ : ∃ r : Row, (r = middle ∨ r = outerRow n) ∧ e = cutEdge r n := by
    rcases he' with h | h
    · exact ⟨middle, Or.inl rfl, h⟩
    · exact ⟨outerRow n, Or.inr rfl, h⟩
  subst e
  have hf : cutEdge r n ∈ F := by
    apply aux_H2_vertical_forces hv F hF hSub n hn r hr _ _ hk
    exact ((rung_stars n r hr).1 _).2 (by simp)
  refine ⟨rowX r (leftIndex r n + 1), (left_index_bounds r n).2, ?_⟩
  apply aux_H2_force_rung hv hc F hF hSub r (leftIndex r n + 1) (cutEdge r n) hf
  apply (strip_incident_iff r (leftIndex r n + 1) _).2
  simp [star, cutEdge]

theorem kept_has_no_cycle {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (F : Finset StripEdge) (hF : cycle strip F) (hSub : ∀ e ∈ F, kept m e) : False := by
  classical
  obtain ⟨e, he⟩ := hF.1
  have hex : ∃ n, StripEdge.vertical n ∈ F := by
    cases e with
    | horizontal r i =>
      have hi : incident strip (.horizontal r i) (vertex r i) :=
        (strip_incident_iff r i _).2 (by simp [star])
      exact ⟨rowX r i, aux_H2_force_rung hv hc F hF hSub r i _ he hi⟩
    | vertical n => exact ⟨n, he⟩
  let V : Finset StripEdge := F.filter (fun e => ∃ n, e = .vertical n)
  have hne : V.Nonempty := by
    obtain ⟨n, hn⟩ := hex
    exact ⟨.vertical n, Finset.mem_filter.mpr ⟨hn, ⟨n, rfl⟩⟩⟩
  let val : StripEdge → ℤ := fun e => match e with
    | .vertical n => n
    | .horizontal _ _ => 0
  obtain ⟨e, heV, hmax⟩ := Finset.exists_max_image V val hne
  obtain ⟨heF, n, rfl⟩ := Finset.mem_filter.mp heV
  obtain ⟨k, hnk, hk⟩ := aux_H2_next hv hc F hF hSub n heF
  have hkV : StripEdge.vertical k ∈ V := Finset.mem_filter.mpr ⟨hk, ⟨k, rfl⟩⟩
  have := hmax (.vertical k) hkV
  change k ≤ n at this
  omega

end F12044i7
