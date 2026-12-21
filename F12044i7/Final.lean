module

public import F12044i7.Defs
public import F12044i7.N_G1
public import F12044i7.N_G2
public import F12044i7.N_G3
public import F12044i7.N_G4
public import F12044i7.N_G5
public import F12044i7.N_C1
public import F12044i7.N_C2
public import F12044i7.N_B1
public import F12044i7.N_B2
public import F12044i7.N_B3
public import F12044i7.N_B4
public import F12044i7.N_A1
public import F12044i7.N_P1
public import F12044i7.N_P2
public import F12044i7.N_P3
public import F12044i7.N_P4
public import F12044i7.N_K1
public import F12044i7.N_K2
public import F12044i7.N_K3
public import F12044i7.N_K4
public import F12044i7.N_H1
public import F12044i7.N_H2
public import F12044i7.N_H3

@[expose] public section

open Classical

namespace F12044i7

theorem aux_op_R1 : ∃ (E : Type) (G : Drawing E), eligible G ∧ ¬ cover G := by
  exact ⟨StripEdge, strip, strip_eligible, strip_no_cover⟩

end F12044i7
