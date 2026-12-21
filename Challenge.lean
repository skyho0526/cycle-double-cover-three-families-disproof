module

public import Mathlib

@[expose] public section

open scoped Topology

namespace F12044i7

abbrev Plane := Fin 2 → ℝ
abbrev Interval := Set.Icc (0 : ℝ) 1

structure Drawing (E : Type) where
  vertices : Set Plane
  ends : E → Plane × Plane
  arc : E → Interval → Plane

def incident {E : Type} (G : Drawing E) (e : E) (v : Plane) : Prop :=
  (G.ends e).1 = v ∨ (G.ends e).2 = v

def edgeImage {E : Type} (G : Drawing E) (e : E) : Set Plane := Set.range (G.arc e)

def graphImage {E : Type} (G : Drawing E) : Set Plane :=
  G.vertices ∪ ⋃ e, edgeImage G e

def adjacent {E : Type} (G : Drawing E) (allowed : E → Prop) (v w : Plane) : Prop :=
  ∃ e, allowed e ∧ ((G.ends e = (v, w)) ∨ (G.ends e = (w, v)))

def connectedOn {E : Type} (G : Drawing E) (vs : Set Plane) (es : E → Prop) : Prop :=
  ∀ v ∈ vs, ∀ w ∈ vs, Relation.ReflTransGen (fun x y => x ∈ vs ∧ y ∈ vs ∧ adjacent G es x y) v w

def planeDrawing {E : Type} (G : Drawing E) : Prop :=
  (∀ e, (G.ends e).1 ∈ G.vertices ∧ (G.ends e).2 ∈ G.vertices ∧
    (G.ends e).1 ≠ (G.ends e).2 ∧ Continuous (G.arc e) ∧ Function.Injective (G.arc e) ∧
    G.arc e ⟨0, by norm_num⟩ = (G.ends e).1 ∧ G.arc e ⟨1, by norm_num⟩ = (G.ends e).2) ∧
  (∀ e v, v ∈ G.vertices → v ∈ edgeImage G e → incident G e v) ∧
  (∀ e f p, e ≠ f → p ∈ edgeImage G e → p ∈ edgeImage G f → incident G e p ∧ incident G f p)

def noAccumulation {E : Type} (G : Drawing E) : Prop :=
  ∀ p : Plane, ∃ U ∈ 𝓝 p, {e : E | (edgeImage G e ∩ U).Nonempty}.Finite

def outerEdge {E : Type} (G : Drawing E) (e : E) : Prop :=
  ∃ p ∈ (graphImage G)ᶜ, ¬ Bornology.IsBounded (connectedComponentIn (graphImage G)ᶜ p) ∧
    edgeImage G e ⊆ frontier (connectedComponentIn (graphImage G)ᶜ p)

def boundaryVertices {E : Type} (G : Drawing E) : Set Plane :=
  {v | ∃ e, outerEdge G e ∧ incident G e v}

def finiteBoundaryComponents {E : Type} (G : Drawing E) : Prop :=
  {s : Set Plane | ∃ v ∈ boundaryVertices G,
    s = {w ∈ boundaryVertices G | Relation.ReflTransGen (adjacent G (outerEdge G)) v w}}.Finite

def eligible {E : Type} (G : Drawing E) : Prop :=
  G.vertices.Infinite ∧ planeDrawing G ∧ connectedOn G G.vertices (fun _ => True) ∧
  (∀ v ∈ G.vertices, connectedOn G (G.vertices \ {v}) (fun e => ¬ incident G e v)) ∧
  noAccumulation G ∧ finiteBoundaryComponents G

def cycle {E : Type} (G : Drawing E) (F : Finset E) : Prop := by
  classical
  exact F.Nonempty ∧ ∀ v, Even ((F.filter fun e => incident G e v).card)

def cover {E : Type} (G : Drawing E) : Prop :=
  ∃ (I : Type) (C : I → Finset E) (colour : I → Fin 3),
    (∀ i, cycle G (C i)) ∧
    (∀ e, ∃ (s : Finset I), (∀ i, i ∈ s ↔ e ∈ C i) ∧ s.card = 2) ∧
    (∀ i j, i ≠ j → colour i = colour j → Disjoint (C i) (C j)) ∧
    (∀ c v, {i | colour i = c ∧ ∃ e ∈ C i, incident G e v}.Finite)

theorem op_R1 : ∃ (E : Type) (G : Drawing E), eligible G ∧ ¬ cover G := by
  sorry

end F12044i7
