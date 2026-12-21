module

public import F12044i7.Defs
public import F12044i7.N_P2
public import F12044i7.N_K1
public import F12044i7.N_H1
public import F12044i7.N_H2

@[expose] public section

open Classical

namespace F12044i7

theorem strip_no_cover : ¬ cover strip := by
  intro h
  obtain ⟨I, C, colour, hCycle, hTwo, hDisjoint, _⟩ := h
  obtain ⟨m, hm⟩ := exists_missing_colour C colour hTwo hDisjoint
  obtain ⟨hv, hc⟩ := strip_rainbow hCycle hDisjoint hm
  obtain ⟨e, he⟩ := kept_edges_nonempty hc
  obtain ⟨i, hi, hei⟩ := (hm e (station m (-1) middle)).2 he
  apply kept_has_no_cycle hv hc (C i) (hCycle i)
  intro f hf
  exact (hm f (station m (-1) middle)).1 ⟨i, hi, hf⟩

end F12044i7
