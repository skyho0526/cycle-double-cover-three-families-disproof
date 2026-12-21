module

public import F12044i7.Defs

@[expose] public section

open Classical

namespace F12044i7

lemma aux_P1_edge_sum {E : Type} (G : Drawing E) (S : Set Plane) (F : Finset E)
    (e : E) (he : e ∈ F) (hne : (G.ends e).1 ≠ (G.ends e).2) :
    (∑ v ∈ (endpoints G F).filter (fun v => v ∈ S), if incident G e v then 1 else 0) =
      (if (G.ends e).1 ∈ S then 1 else 0) + (if (G.ends e).2 ∈ S then 1 else 0) := by
  have ha : (G.ends e).1 ∈ endpoints G F := by
    simp only [endpoints, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨e, he, Or.inl rfl⟩
  have hb : (G.ends e).2 ∈ endpoints G F := by
    simp only [endpoints, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨e, he, Or.inr rfl⟩
  rw [← Finset.sum_filter]
  have hs : ((endpoints G F).filter (fun v => v ∈ S)).filter (incident G e) =
      ({(G.ends e).1, (G.ends e).2} : Finset Plane).filter (fun v => v ∈ S) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, incident]
    constructor
    · rintro ⟨⟨_, hv⟩, h | h⟩ <;> simp_all
    · rintro ⟨h | h, hv⟩ <;> subst v <;> simp_all
  rw [hs]
  by_cases h₁ : (G.ends e).1 ∈ S <;> by_cases h₂ : (G.ends e).2 ∈ S <;> simp [Finset.filter_insert, Finset.filter_singleton, h₁, h₂, hne, Ne.symm hne]

theorem cut_degree_sum {E : Type} (G : Drawing E) (S : Set Plane) (F : Finset E)
    (hLoopless : ∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2) :
    (∑ v ∈ (endpoints G F).filter (fun v => v ∈ S), degreeIn G F v) =
      2 * (insidePart G S F).card + (cutPart G S F).card := by
  have hcount : ∀ v, degreeIn G F v = ∑ e ∈ F, if incident G e v then 1 else 0 := by
    intro v
    simp [degreeIn, Finset.sum_filter]
  simp_rw [hcount]
  rw [Finset.sum_comm]
  trans ∑ e ∈ F, ((if (G.ends e).1 ∈ S then 1 else 0) + (if (G.ends e).2 ∈ S then 1 else 0))
  · apply Finset.sum_congr rfl
    intro e he
    exact aux_P1_edge_sum G S F e he (hLoopless e he)
  ·
    simp only [insidePart, cutPart, Finset.card_filter]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    by_cases ha : (G.ends e).1 ∈ S <;> by_cases hb : (G.ends e).2 ∈ S <;> simp [Crosses, ha, hb]

theorem cycle_cut_even {E : Type} (G : Drawing E) (S : Set Plane) (F : Finset E)
    (hLoopless : ∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2) (hF : cycle G F) :
    Even (cutPart G S F).card := by
  have hs : Even (∑ v ∈ (endpoints G F).filter (fun v => v ∈ S), degreeIn G F v) := by
    apply Finset.even_sum
    intro v hv
    exact hF.2 v
  rw [cut_degree_sum G S F hLoopless] at hs
  have hi : Even (2 * (insidePart G S F).card) := even_two_mul _
  exact (Nat.even_add.mp hs).mp hi

end F12044i7
