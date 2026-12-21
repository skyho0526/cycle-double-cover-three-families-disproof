module

public import F12044i7.Defs
public import F12044i7.N_G2
public import F12044i7.N_G4
public import F12044i7.N_G5
public import F12044i7.N_C2
public import F12044i7.N_B4

@[expose] public section

open Classical

namespace F12044i7

theorem strip_eligible : eligible strip := by
  exact ⟨strip_vertices_infinite, strip_plane_drawing, strip_connected,
    strip_connected_delete, strip_no_accumulation, strip_boundary_count.1⟩

end F12044i7
