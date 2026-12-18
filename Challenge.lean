/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Palomar Challenge: arXiv:1711.04292v1 Conjecture 5.4 (`def_c(G) ≤ |V(G)|`) is false
Definitions as in `CyclicDeficiency/Defs.lean`; theorems matched by `Solution.lean`. -/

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

/-- Conjecture 5.4 (`def_c(G) ≤ |V(G)|` for every finite simple graph) is false. -/
theorem not_cyclic_deficiency_le_card_vertices :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], CyclicDeficiencyLe G n) := by sorry
/-- For every `h ≥ 8`, `def_c(G_h) > |V(G_h)|`. -/
theorem not_cyclic_deficiency_ternaryTreeApex (h : ℕ) (hh : 8 ≤ h) :
    ¬ CyclicDeficiencyLe (ternaryTreeApex h) (nVerts h) := by sorry
/-- Lower bound `2 · def_c(G_h) ≥ (h - 5) · 3^h + 5` for every `h ≥ 1`. -/
theorem cyclic_deficiency_ternaryTreeApex_ge (h : ℕ) (hh : 1 ≤ h) (d : ℕ)
    (hd : CyclicDeficiencyLe (ternaryTreeApex h) d) : h * 3 ^ h + 5 ≤ 2 * d + 5 * 3 ^ h := by sorry
/-- `def_c(G_8) ≥ 9844`. -/
theorem not_cyclic_deficiency_ternaryTreeApex_eight :
    ¬ CyclicDeficiencyLe (ternaryTreeApex 8) 9843 := by sorry
/-- `def_c(G) ≤ def(G)` for every finite simple graph `G`. -/
theorem cyclicDeficiencyLe_of_deficiencyLe {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (hd : DeficiencyLe G d) : CyclicDeficiencyLe G d := by sorry
/-- For every `h ≥ 8`, `def(G_h) > |V(G_h)|`. -/
theorem not_deficiency_ternaryTreeApex (h : ℕ) (hh : 8 ≤ h) :
    ¬ DeficiencyLe (ternaryTreeApex h) (nVerts h) := by sorry
/-- `def_c(G_h) > ((h - 6) / 3) · |V(G_h)|` for every `h ≥ 1`, denominators cleared. -/
theorem cyclic_deficiency_ternaryTreeApex_ratio (h : ℕ) (hh : 1 ≤ h) (d : ℕ)
    (hd : CyclicDeficiencyLe (ternaryTreeApex h) d) : h * nVerts h < 3 * d + 6 * nVerts h := by sorry
/-- Arc characterization of cyclic intervals modulo `t`: for `t ≥ 1`, a subset `A ⊆ Fin t` is a
cyclic interval modulo `t` iff it is an arc `{start + j mod t : j < len}` of length `len ≤ t`. -/
theorem isCyclicInterval_iff_arc {t : ℕ} (ht : 1 ≤ t) (A : Finset (Fin t)) :
    IsCyclicInterval A ↔
      ∃ (start len : ℕ), len ≤ t ∧
        ∀ x : Fin t, x ∈ A ↔ ∃ j < len, x.1 = (start + j) % t := by sorry
/-- Equivalence between the arc-cover definition `CyclicDeficiencyLe G d` and the colour-addition
definition `CyclicDeficiencyAddLe G d`. -/
theorem cyclicDeficiencyLe_iff_addLe {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) : CyclicDeficiencyLe G d ↔ CyclicDeficiencyAddLe G d := by sorry
/-- Under any proper `t`-edge coloring (`t ≥ 1`), an arc of length `len ≤ t` covering the incident
colors at `v` satisfies `G.degree v ≤ len` (so `len - G.degree v` never truncates). -/
theorem degree_le_arc_len {n t : ℕ} (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : Sym2 (Fin n) → Fin t) (hα : IsProperEdgeColoring G α) (v : Fin n)
    (start len : ℕ) (hlen : len ≤ t)
    (hcov : ∀ u : Fin n, G.Adj v u → ∃ j < len, (α s(v, u)).1 = (start + j) % t) :
    G.degree v ≤ len := by sorry
/-- Exact base case `h = 1`: `def_c(G_1) = 0`, witnessed by `CyclicDeficiencyLe (ternaryTreeApex 1) 0`. -/
theorem cyclic_deficiency_ternaryTreeApex_one :
    CyclicDeficiencyLe (ternaryTreeApex 1) 0 := by sorry
/-- Midpoint-shift upper bound `2 · def_c(G_h) ≤ (4h - 7) · 3^(h - 1) + 5` for every `h ≥ 2`,
stated without division or subtraction (multiplied by `3`): some `d` satisfies
`CyclicDeficiencyLe (ternaryTreeApex h) d` and `6 * d + 7 * 3 ^ h ≤ 4 * h * 3 ^ h + 15`. -/
theorem cyclic_deficiency_ternaryTreeApex_le (h : ℕ) (hh : 2 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧
      6 * d + 7 * 3 ^ h ≤ 4 * h * 3 ^ h + 15 := by sorry
/-- Asymptotic upper bound `3 · def_c(G_h) ≤ 2h · 3^h` for every `h ≥ 1` (zero `+ O(3^h)` error
term): some `d` satisfies `CyclicDeficiencyLe (ternaryTreeApex h) d` and `3 * d ≤ 2 * h * 3 ^ h`. -/
theorem cyclic_deficiency_ternaryTreeApex_le_linear (h : ℕ) (hh : 1 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧
      3 * d ≤ 2 * h * 3 ^ h := by sorry
/-- Per-set arc-cover vs. colour-addition budget equivalence: for `t ≥ 1`, `A : Finset (Fin t)`,
and `d : ℕ`, `A` can be completed to a cyclic interval modulo `t` by adding at most `d` elements
of `Fin t` iff `A` is covered by a cyclic arc `{start + j mod t : j < len}` of length `len ≤ t`
with `len ≤ A.card + d`. -/
theorem cyclicDeficiencySet_add_le_iff_arc {t : ℕ} (ht : 1 ≤ t) (A : Finset (Fin t)) (d : ℕ) :
    (∃ B : Finset (Fin t), IsCyclicInterval (A ∪ B) ∧ B.card ≤ d) ↔
      (∃ (start len : ℕ), len ≤ t ∧
        (∀ x ∈ A, ∃ j < len, x.1 = (start + j) % t) ∧ len ≤ A.card + d) := by sorry
/-- Exact leading-term upper bound for `G_h = ternaryTreeApex h` (`h ≥ 2`):
there exists `d : ℕ` with `CyclicDeficiencyLe (ternaryTreeApex h) d` and
`72 * d ≤ (36 * h - 73) * 3^h + 144 - 63 * (-1)^h`. -/
theorem cyclic_deficiency_ternaryTreeApex_exact_upper (h : ℕ) (hh : 2 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧
      (72 : ℤ) * (d : ℤ) ≤ (36 * (h : ℤ) - 73) * (3 : ℤ) ^ h + 144 - 63 * (-1 : ℤ) ^ h := by sorry
/-- Subtraction-free `ℕ` form of `cyclic_deficiency_ternaryTreeApex_exact_upper` (`h ≥ 2`):
some `d` satisfies `CyclicDeficiencyLe (ternaryTreeApex h) d` and
`72 * d + 73 * 3^h ≤ 36 * h * 3^h + (if h % 2 = 0 then 81 else 207)`. -/
theorem cyclic_deficiency_ternaryTreeApex_exact_upper_nat (h : ℕ) (hh : 2 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧
      72 * d + 73 * 3 ^ h ≤ 36 * h * 3 ^ h + (if h % 2 = 0 then 81 else 207) := by sorry
/-- Clean linear-coefficient upper bound `2 * def_c(G_h) ≤ h * 3^h` for every `h ≥ 1`
(zero `+ O(3^h)` error term, tightening `3 * d ≤ 2 * h * 3^h` to the exact `1/2` leading constant). -/
theorem cyclic_deficiency_ternaryTreeApex_exact_linear (h : ℕ) (hh : 1 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧ 2 * d ≤ h * 3 ^ h := by sorry
/-- The overlapping-range upper bound lies below `|V(G_h)|` for every `1 ≤ h ≤ 5`
(`U_1 = 0 ≤ 5`, `U_2 = 1 ≤ 14`, `U_3 = 16 ≤ 41`, `U_4 = 81 ≤ 122`, `U_5 = 364 ≤ 365`). -/
theorem cyclic_deficiency_ternaryTreeApex_le_nVerts_of_le_five (h : ℕ) (hh1 : 1 ≤ h) (hh5 : h ≤ 5) :
    CyclicDeficiencyLe (ternaryTreeApex h) (nVerts h) := by sorry
/-- Exact two-sided sandwich on `def_c(G_h) = cyclicDeficiency (ternaryTreeApex h)` for every `h ≥ 2`:
`36 * (h - 5) * 3^h + 180 ≤ 72 * def_c(G_h) ≤ (36 * h - 73) * 3^h + 144 - 63 * (-1)^h`. -/
theorem cyclic_deficiency_ternaryTreeApex_sandwich (h : ℕ) (hh : 2 ≤ h) :
    (36 * ((h : ℤ) - 5)) * (3 : ℤ) ^ h + 180 ≤
      (72 : ℤ) * (cyclicDeficiency (ternaryTreeApex h) : ℤ) ∧
    (72 : ℤ) * (cyclicDeficiency (ternaryTreeApex h) : ℤ) ≤
      (36 * (h : ℤ) - 73) * (3 : ℤ) ^ h + 144 - 63 * (-1 : ℤ) ^ h := by sorry
/-- Exact asymptotic limit `lim_{h → ∞} def_c(G_h) / (h · 3^h) = 1/2`. -/
theorem cyclic_deficiency_ternaryTreeApex_tendsto :
    Filter.Tendsto
      (fun h : ℕ => (cyclicDeficiency (ternaryTreeApex h) : ℝ) / ((h : ℝ) * (3 : ℝ) ^ h))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by sorry

end CyclicDeficiency
