module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions for the cyclic deficiency disproof and upper bound

Verbatim copies of `Challenge.lean`'s definitions, in the same order: `IsProperEdgeColoring`
and `CyclicDeficiencyLe` (arc-cover form of arXiv:1711.04292v1 Definition 1); the
counterexample family `ternaryTreeApex h`: the complete ternary tree of height `h` (vertices
`0, …, nTree h - 1`, children of `v` are `3v+1, 3v+2, 3v+3`) plus an apex `nTree h` joined to
all `3^h` leaves; the ordinary deficiency `DeficiencyLe` (pendant edges `addPendants` that
make the graph interval colorable, `IsIntervalColoring`); and the colour-addition cyclic
deficiency definitions `incidentColors`, `IsCyclicInterval`, and `CyclicDeficiencyAddLe`.
-/

@[expose] public section

namespace CyclicDeficiency

/-- `α : Sym2 (Fin n) → Fin t` is a proper `t`-edge coloring of `G : SimpleGraph (Fin n)`. -/
def IsProperEdgeColoring {n t : ℕ} (G : SimpleGraph (Fin n)) (α : Sym2 (Fin n) → Fin t) : Prop :=
  ∀ u v w : Fin n, G.Adj u v → G.Adj u w → v ≠ w → α s(u, v) ≠ α s(u, w)
/-- `def_c(G) ≤ d`: some proper `t`-edge coloring (`t ≥ 1`) and cyclic intervals `[start v,
start v + len v) mod t`, `len v ≤ t`, covering the colors at each `v` have `∑ (len v - deg v) ≤ d`. -/
def CyclicDeficiencyLe {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∃ (t : ℕ) (_ht : 1 ≤ t) (α : Sym2 (Fin n) → Fin t),
    IsProperEdgeColoring G α ∧
    ∃ (start len : Fin n → ℕ),
      (∀ v : Fin n, len v ≤ t) ∧
      (∀ v u : Fin n, G.Adj v u → ∃ j < len v, (α s(v, u)).1 = (start v + j) % t) ∧
      (∑ v : Fin n, (len v - G.degree v)) ≤ d
/-- `repunit3 h = (3^h - 1) / 2 = 1 + 3 + ⋯ + 3^(h-1)`. -/
def repunit3 : ℕ → ℕ
  | 0 => 0
  | h + 1 => 3 * repunit3 h + 1
/-- Internal vertices `0, …, nInternal h - 1`; tree vertices `0, …, nTree h - 1`; apex `nTree h`. -/
def nInternal (h : ℕ) : ℕ := repunit3 h
def nTree (h : ℕ) : ℕ := repunit3 (h + 1)
def nVerts (h : ℕ) : ℕ := nTree h + 1
/-- `G_h`: complete ternary tree `T_{3,h}` (children of `v` are `3v+1, 3v+2, 3v+3`) plus an
apex adjacent to all `3^h` leaves; `fromRel` symmetrizes the one-sided relation. -/
def ternaryTreeApex (h : ℕ) : SimpleGraph (Fin (nVerts h)) :=
  .fromRel fun (u v : Fin (nVerts h)) =>
    (u.1 < nInternal h ∧ (v.1 = 3 * u.1 + 1 ∨ v.1 = 3 * u.1 + 2 ∨ v.1 = 3 * u.1 + 3)) ∨
    (nInternal h ≤ u.1 ∧ u.1 < nTree h ∧ v.1 = nTree h)
instance instDecidableRelTernaryTreeApex (h : ℕ) : DecidableRel (ternaryTreeApex h).Adj :=
  fun u v => by unfold ternaryTreeApex; infer_instance
/-- `G` with `p v` new pendant vertices joined to each vertex `v`. -/
def addPendants {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ) :
    SimpleGraph (Fin n ⊕ ((v : Fin n) × Fin (p v))) :=
  .fromRel fun a b => match a, b with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr w => u = w.1
    | _, _ => False
/-- `β` is an interval coloring of `H`: proper, and the colors at each vertex are consecutive. -/
def IsIntervalColoring {V : Type} (H : SimpleGraph V) (β : Sym2 V → ℕ) : Prop :=
  (∀ u v w, H.Adj u v → H.Adj u w → v ≠ w → β s(u, v) ≠ β s(u, w)) ∧
  ∀ u, {c : ℕ | ∃ v, H.Adj u v ∧ β s(u, v) = c}.OrdConnected
/-- `def(G) ≤ d`: attaching at most `d` pendant edges gives an interval colorable graph. -/
def DeficiencyLe {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∃ p : Fin n → ℕ, ∑ v, p v ≤ d ∧ ∃ β, IsIntervalColoring (addPendants G p) β
/-- The set of colors on the edges incident to vertex `v` under `α`. -/
def incidentColors {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : Sym2 (Fin n) → Fin t) (v : Fin n) : Finset (Fin t) :=
  (G.neighborFinset v).image (fun u => α s(v, u))
/-- A subset `A ⊆ Fin t` is a cyclic interval modulo `t` if `A` or `Finset.univ \ A` is an
interval (`Set.OrdConnected`). -/
def IsCyclicInterval {t : ℕ} (A : Finset (Fin t)) : Prop :=
  (A : Set (Fin t)).OrdConnected ∨ ((Finset.univ \ A : Finset (Fin t)) : Set (Fin t)).OrdConnected
/-- Colour-addition form of `def_c(G) ≤ d` (arXiv:1711.04292v1, Definition 1): some proper
`t`-edge coloring (`t ≥ 1`) and color additions `B v ⊆ Fin t` make `incidentColors G α v ∪ B v`
a cyclic interval modulo `t` at every vertex `v`, with `∑ v, (B v).card ≤ d`. -/
def CyclicDeficiencyAddLe {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∃ (t : ℕ) (_ht : 1 ≤ t) (α : Sym2 (Fin n) → Fin t),
    IsProperEdgeColoring G α ∧
    ∃ B : Fin n → Finset (Fin t),
      (∀ v : Fin n, IsCyclicInterval (incidentColors G α v ∪ B v)) ∧
      (∑ v : Fin n, (B v).card) ≤ d
/-- The exact cyclic deficiency `def_c(G)` of a finite simple graph `G`:
the least `d : ℕ` satisfying `CyclicDeficiencyLe G d`. -/
noncomputable def cyclicDeficiency {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  sInf {d : ℕ | CyclicDeficiencyLe G d}

end CyclicDeficiency
