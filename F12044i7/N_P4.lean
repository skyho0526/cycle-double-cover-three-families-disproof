module

public import F12044i7.Defs
public import F12044i7.N_P3

@[expose] public section

open Classical

namespace F12044i7

theorem three_cut_rainbow {E I : Type} {G : Drawing E}
    {C : I → Finset E} {colour : I → Fin 3} {m : E → Fin 3} {S : Set Plane} {D : Finset E}
    (hLoopless : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hCycle : ∀ i, cycle G (C i))
    (hDisjoint : ∀ i j, i ≠ j → colour i = colour j → Disjoint (C i) (C j))
    (hMissing : ∀ e c, Uses C colour e c ↔ m e ≠ c)
    (hCut : ∀ e, e ∈ D ↔ Crosses G S e) (hCard : D.card = 3) :
    (∀ c, (D.filter fun e => m e ≠ c).card = 2) ∧ Set.InjOn m (D : Set E) := by
  have h0 := colour_cut_use_even hLoopless hCycle hDisjoint hMissing hCut 0
  have h1 := colour_cut_use_even hLoopless hCycle hDisjoint hMissing hCut 1
  have h2 := colour_cut_use_even hLoopless hCycle hDisjoint hMissing hCut 2
  clear hLoopless hCycle hDisjoint hMissing hCut
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hCard
  constructor
  · intro d
    fin_cases d <;>
      simp_all [Finset.filter_insert, Finset.filter_singleton, even_iff_two_dvd] <;> aesop
  · generalize ha : m a = x at *
    generalize hb : m b = y at *
    generalize hc : m c = z at *
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton, Set.InjOn, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton, even_iff_two_dvd] <;> aesop

end F12044i7
