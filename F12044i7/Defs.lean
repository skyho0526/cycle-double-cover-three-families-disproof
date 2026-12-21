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

abbrev Row := Fin 3

def bottom : Row := 0
def middle : Row := 1
def top : Row := 2

def point (x y : ℝ) : Plane := ![x, y]

def rowX (r : Row) (i : ℤ) : ℤ :=
  if r = middle then i
  else 4 * (i / 2) + i % 2 + if r = bottom then 2 else 0

def leftIndex (r : Row) (n : ℤ) : ℤ :=
  if r = middle then n
  else
    let offset : ℤ := if r = bottom then 2 else 0
    let k := n - offset
    2 * (k / 4) + min (k % 4) 1

def outerRow (n : ℤ) : Row := if n % 4 < 2 then top else bottom

def untouchedRow (n : ℤ) : Row := if n % 4 < 2 then bottom else top

def HasVertexAt (r : Row) (n : ℤ) : Prop := ∃ i, rowX r i = n

def vertex (r : Row) (i : ℤ) : Plane := point (rowX r i) r.val

def railVertices (r : Row) : Set Plane := Set.range (vertex r)

def railLine (r : Row) : Set Plane := {p | p 1 = (r.val : ℝ)}

inductive StripEdge where
  | horizontal (r : Row) (i : ℤ)
  | vertical (n : ℤ)
  deriving DecidableEq

def stripEnds : StripEdge → Plane × Plane
  | .horizontal r i => (vertex r i, vertex r (i + 1))
  | .vertical n => (point n middle.val, point n (outerRow n).val)

def strip : Drawing StripEdge where
  vertices := ⋃ r, railVertices r
  ends := stripEnds
  arc e t j := (1 - t.val) * (stripEnds e).1 j + t.val * (stripEnds e).2 j

def edgeBox (e : StripEdge) : Set Plane :=
  {p | ∀ j, p j ∈ Set.uIcc ((strip.ends e).1 j) ((strip.ends e).2 j)}

def star (r : Row) (i : ℤ) : Finset StripEdge :=
  {.horizontal r (i - 1), .horizontal r i, .vertical (rowX r i)}

def avoids (banned : Set Plane) (e : StripEdge) : Prop :=
  (strip.ends e).1 ∉ banned ∧ (strip.ends e).2 ∉ banned

def stripStep (banned : Set Plane) (v w : Plane) : Prop :=
  v ∈ strip.vertices \ banned ∧ w ∈ strip.vertices \ banned ∧ adjacent strip (avoids banned) v w

inductive Gap where
  | above
  | below
  | box (upper : Bool) (i : ℤ)

def gapRegion : Gap → Set Plane
  | .above => {p | 2 < p 1}
  | .below => {p | p 1 < 0}
  | .box upper i =>
    let r := if upper then top else bottom
    let low : ℝ := if upper then 1 else 0
    {p | (rowX r i : ℝ) < p 0 ∧ p 0 < (rowX r (i + 1) : ℝ) ∧
      low < p 1 ∧ p 1 < low + 1}

def boundaryComponents {E : Type} (G : Drawing E) : Set (Set Plane) :=
  {s | ∃ v ∈ boundaryVertices G,
    s = {w ∈ boundaryVertices G | Relation.ReflTransGen (adjacent G (outerEdge G)) v w}}

def Crosses {E : Type} (G : Drawing E) (S : Set Plane) (e : E) : Prop :=
  ((G.ends e).1 ∈ S ∧ (G.ends e).2 ∉ S) ∨
    ((G.ends e).2 ∈ S ∧ (G.ends e).1 ∉ S)

noncomputable def endpoints {E : Type} (G : Drawing E) (F : Finset E) : Finset Plane := by
  classical
  exact F.biUnion fun e => {(G.ends e).1, (G.ends e).2}

noncomputable def degreeIn {E : Type} (G : Drawing E) (F : Finset E) (v : Plane) : ℕ := by
  classical
  exact (F.filter fun e => incident G e v).card

noncomputable def insidePart {E : Type} (G : Drawing E) (S : Set Plane)
    (F : Finset E) : Finset E := by
  classical
  exact F.filter fun e => (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S

noncomputable def cutPart {E : Type} (G : Drawing E) (S : Set Plane)
    (F : Finset E) : Finset E := by
  classical
  exact F.filter (Crosses G S)

def Uses {E I : Type} (C : I → Finset E) (colour : I → Fin 3) (e : E) (c : Fin 3) : Prop :=
  ∃ i, colour i = c ∧ e ∈ C i

def cutEdge (r : Row) (n : ℤ) : StripEdge := .horizontal r (leftIndex r n)

def cut (n : ℤ) : Finset StripEdge := Finset.univ.image fun r : Row => cutEdge r n

def station (m : StripEdge → Fin 3) (n : ℤ) (r : Row) : Fin 3 := m (cutEdge r n)

def VertexRainbow (m : StripEdge → Fin 3) : Prop :=
  ∀ v ∈ strip.vertices, Set.InjOn m {e | incident strip e v}

def CutRainbow (m : StripEdge → Fin 3) : Prop :=
  ∀ n, Function.Injective (station m n)

def rungSide (n j : ℤ) : Finset StripEdge := {cutEdge middle j, cutEdge (outerRow n) j}

abbrev kept (m : StripEdge → Fin 3) (e : StripEdge) : Prop := m e ≠ station m (-1) middle

def keptStar (m : StripEdge → Fin 3) (r : Row) (i : ℤ) : Finset StripEdge :=
  (star r i).filter (kept m)

end F12044i7
