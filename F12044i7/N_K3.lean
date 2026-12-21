module

public import F12044i7.Defs
public import F12044i7.N_K2

@[expose] public section

open Classical

namespace F12044i7

lemma aux_K3_outer (k : ℤ) :
    outerRow (4*k) = top ∧ outerRow (4*k+1) = top ∧
    outerRow (4*k+2) = bottom ∧ outerRow (4*k+3) = bottom := by
  simp [outerRow, Int.add_emod, Int.mul_emod]

lemma aux_K3_step {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (n : ℤ) (r : Row) (h : outerRow n = r) :
    station m n = station m (n-1) ∘ Equiv.swap middle r := by
  simpa [h] using (rung_colour_swap hv hc n).1

lemma aux_K3_cancel (f : Row → Fin 3) (r : Row) :
    (f ∘ Equiv.swap middle r) ∘ Equiv.swap middle r = f := by
  funext x
  simp

lemma aux_K3_block {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (k : ℤ) : station m (4*k+3) = station m (4*k-1) := by
  obtain ⟨h0,h1,h2,h3⟩ := aux_K3_outer k
  have s0 := aux_K3_step hv hc (4*k) top h0
  have s1 := aux_K3_step hv hc (4*k+1) top h1
  have s2 := aux_K3_step hv hc (4*k+2) bottom h2
  have s3 := aux_K3_step hv hc (4*k+3) bottom h3
  have a : station m (4*k+1) = station m (4*k-1) := by
    rw [show 4*k+1-1 = 4*k by omega, s0] at s1
    simpa [aux_K3_cancel] using s1
  rw [show 4*k+3-1 = 4*k+2 by omega, s2,
    show 4*k+2-1 = 4*k+1 by omega, a] at s3
  simpa [aux_K3_cancel] using s3

lemma aux_K3_base {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (k : ℤ) : station m (4*k-1) = station m (-1) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h := aux_K3_block hv hc k
    have he : 4*((k : ℤ)+1)-1 = 4*(k : ℤ)+3 := by omega
    rw [he, h, ih]
  | pred k ih =>
    have h := aux_K3_block hv hc (-(k : ℤ)-1)
    have he : 4*(-(k : ℤ)-1)+3 = 4*(-(k : ℤ))-1 := by omega
    rw [he, ih] at h
    exact h.symm

theorem station_period {m : StripEdge → Fin 3} (hv : VertexRainbow m) (hc : CutRainbow m)
    (k : ℤ) :
    station m (4 * k - 1) = station m (-1) ∧
      station m (4 * k) = station m (-1) ∘ Equiv.swap middle top ∧
      station m (4 * k + 1) = station m (-1) ∧
      station m (4 * k + 2) = station m (-1) ∘ Equiv.swap middle bottom := by
  obtain ⟨h0,h1,h2,_⟩ := aux_K3_outer k
  have b := aux_K3_base hv hc k
  have s0 := aux_K3_step hv hc (4*k) top h0
  have s1 := aux_K3_step hv hc (4*k+1) top h1
  have s2 := aux_K3_step hv hc (4*k+2) bottom h2
  rw [b] at s0
  have a : station m (4*k+1) = station m (-1) := by
    rw [show 4*k+1-1 = 4*k by omega, s0] at s1
    simpa [aux_K3_cancel] using s1
  rw [show 4*k+2-1 = 4*k+1 by omega, a] at s2
  exact ⟨b,s0,a,s2⟩

end F12044i7
