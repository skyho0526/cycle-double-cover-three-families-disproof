module

public import F12044i7.Defs
public import F12044i7.N_P1

@[expose] public section

open Classical

namespace F12044i7

theorem colour_cut_use_even {E I : Type} {G : Drawing E}
    {C : I → Finset E} {colour : I → Fin 3} {m : E → Fin 3} {S : Set Plane} {D : Finset E}
    (hLoopless : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hCycle : ∀ i, cycle G (C i))
    (hDisjoint : ∀ i j, i ≠ j → colour i = colour j → Disjoint (C i) (C j))
    (hMissing : ∀ e c, Uses C colour e c ↔ m e ≠ c)
    (hCut : ∀ e, e ∈ D ↔ Crosses G S e) (c : Fin 3) :
    Even (D.filter fun e => m e ≠ c).card := by
  classical
  by_cases hi : Nonempty I
  · let i₀ : I := Classical.choice hi
    let pick : E → I := fun e => if h : Uses C colour e c then Classical.choose h else i₀
    let T : Finset I := D.image pick |>.filter (fun i => colour i = c)
    have hpick : ∀ e, Uses C colour e c → colour (pick e) = c ∧ e ∈ C (pick e) := by
      intro e h
      simp only [pick, dif_pos h]
      exact Classical.choose_spec h
    have hunique : ∀ i j e, colour i = c → colour j = c → e ∈ C i → e ∈ C j → i = j := by
      intro i j e hci hcj hei hej
      by_contra hn
      exact Finset.disjoint_left.mp (hDisjoint i j hn (hci.trans hcj.symm)) hei hej
    have heq : D.filter (fun e => m e ≠ c) = T.biUnion (fun i => cutPart G S (C i)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion, cutPart, Finset.mem_image, T]
      constructor
      · rintro ⟨heD, hem⟩
        have hu := (hMissing e c).2 hem
        have hp := hpick e hu
        exact ⟨pick e, ⟨⟨e, heD, rfl⟩, hp.1⟩, hp.2, (hCut e).1 heD⟩
      · rintro ⟨i, ⟨_, hci⟩, hei, hecross⟩
        exact ⟨(hCut e).2 hecross, (hMissing e c).1 ⟨i, hci, hei⟩⟩
    rw [heq, Finset.card_biUnion]
    · apply Finset.even_sum
      intro i hiT
      exact cycle_cut_even G S (C i) (fun e _ => hLoopless e) (hCycle i)
    · intro i hiT j hjT hij
      apply Finset.disjoint_left.mpr
      intro e hei hej
      have hci : colour i = c := (Finset.mem_filter.mp hiT).2
      have hcj : colour j = c := (Finset.mem_filter.mp hjT).2
      have hei' : e ∈ C i := (Finset.mem_filter.mp hei).1
      have hej' : e ∈ C j := (Finset.mem_filter.mp hej).1
      exact hij (hunique i j e hci hcj hei' hej')
  · have hempty : D.filter (fun e => m e ≠ c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hu := (hMissing e c).2 (Finset.mem_filter.mp he).2
      exact hi ⟨hu.choose⟩
    simp [hempty]

end F12044i7
