module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CyclicDeficiency.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CyclicDeficiency.Basic
import CyclicDeficiency.MidpointUpper
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact leading-term upper bound and asymptotic limit for `G_h = ternaryTreeApex h`

Constructs an explicit proper `3^h`-edge coloring of `G_h = ternaryTreeApex h` for every `h ≥ 2`
with overlapping ranges at consecutive heights:
- leaf `i ∈ [0, 3^h)` joined to the apex receives color `(i + 1) mod 3^h`;
- an internal vertex at height `k = h - depth ≥ 1` with leaf-block midpoint `c` colors its left,
  middle, and right child edges by `c - rad k`, `c + midOffset k`, `c + rad k` (with no modular
  wraparound on any tree edge), where `rad 1 = rad 2 = 1`, `rad (k + 1) = 3^k + 1 - rad k` for
  `k ≥ 2`, `midOffset 1 = 0`, `midOffset 2 = 2`, and `midOffset k = (k + 1) mod 2` for `k ≥ 3`.

Proves:
- `cyclic_deficiency_ternaryTreeApex_exact_upper`: for every `h ≥ 2`, some `d` satisfies
  `CyclicDeficiencyLe (ternaryTreeApex h) d` and
  `(72 : ℤ) * d ≤ (36 * h - 73) * 3^h + 144 - 63 * (-1)^h`.
- `cyclic_deficiency_ternaryTreeApex_exact_upper_nat`: subtraction-free `ℕ` form for `h ≥ 2`.
- `cyclic_deficiency_ternaryTreeApex_exact_linear`: for every `h ≥ 1`, some `d` satisfies
  `CyclicDeficiencyLe (ternaryTreeApex h) d` and `2 * d ≤ h * 3^h`.
- `cyclic_deficiency_ternaryTreeApex_le_nVerts_of_le_five`: for `1 ≤ h ≤ 5`,
  `CyclicDeficiencyLe (ternaryTreeApex h) (nVerts h)`.
- `cyclic_deficiency_ternaryTreeApex_sandwich`: for every `h ≥ 2`, the exact minimum
  `cyclicDeficiency (ternaryTreeApex h)` satisfies both the lower bound
  `36 * (h - 5) * 3^h + 180 ≤ 72 * def_c(G_h)` and the matching upper bound
  `72 * def_c(G_h) ≤ (36 * h - 73) * 3^h + 144 - 63 * (-1)^h`.
- `cyclic_deficiency_ternaryTreeApex_tendsto`:
  `Filter.Tendsto (fun h => (cyclicDeficiency (ternaryTreeApex h) : ℝ) / (h * 3^h)) atTop (nhds (1 / 2))`.
-/

@[expose] public section

namespace CyclicDeficiency

/- ## Section 1: Repunit, level, height, and leaf-block midpoint identities -/

private lemma repunit3_formula'' (h : ℕ) : 2 * repunit3 h + 1 = 3 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [repunit3, pow_succ]; omega

private lemma repunit3_mono'' {a b : ℕ} (hab : a ≤ b) : repunit3 a ≤ repunit3 b := by
  have h1 := repunit3_formula'' a
  have h2 := repunit3_formula'' b
  have hpow : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hab
  omega

private lemma repunit3_strictMono'' {a b : ℕ} (hab : a < b) : repunit3 a < repunit3 b := by
  have h1 := repunit3_formula'' a
  have h2 := repunit3_formula'' b
  have hpow : 3 ^ a < 3 ^ b := Nat.pow_lt_pow_right (by omega) hab
  omega

private lemma repunit3_succ_eq'' (k : ℕ) : repunit3 (k + 1) = 3 ^ k + repunit3 k := by
  have h1 := repunit3_formula'' k
  have h2 := repunit3_formula'' (k + 1)
  rw [pow_succ] at h2
  omega

private lemma nTree_sub_nInternal'' (h : ℕ) : nTree h - nInternal h = 3 ^ h := by
  simp only [nTree, nInternal, repunit3_succ_eq'', Nat.add_sub_cancel]

private def levelOf'' : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, v => if v < repunit3 (d + 1) then levelOf'' d v else d + 1

private lemma levelOf''_le (d v : ℕ) : levelOf'' d v ≤ d := by
  induction d with
  | zero => simp [levelOf'']
  | succ d ih =>
    simp only [levelOf'']
    split_ifs
    · exact Nat.le_succ_of_le ih
    · exact le_rfl

private lemma levelOf''_bounds (d v : ℕ) (hv : v < repunit3 (d + 1)) :
    repunit3 (levelOf'' d v) ≤ v ∧ v < repunit3 (levelOf'' d v + 1) := by
  induction d with
  | zero => simp only [levelOf'', repunit3] at hv ⊢; omega
  | succ d ih =>
    simp only [levelOf'']
    split_ifs with hlt
    · exact ih hlt
    · exact ⟨by omega, hv⟩

private lemma levelOf''_eq_of_bounds {h d v : ℕ} (hd : d ≤ h)
    (h1 : repunit3 d ≤ v) (h2 : v < repunit3 (d + 1)) : levelOf'' h v = d := by
  have hv : v < repunit3 (h + 1) := lt_of_lt_of_le h2 (repunit3_mono'' (Nat.succ_le_succ hd))
  have hb := levelOf''_bounds h v hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : repunit3 (levelOf'' h v + 1) ≤ repunit3 d := repunit3_mono'' (by omega)
    omega
  · have : repunit3 (d + 1) ≤ repunit3 (levelOf'' h v) := repunit3_mono'' (by omega)
    omega

private lemma levelOf''_zero (h : ℕ) : levelOf'' h 0 = 0 :=
  levelOf''_eq_of_bounds (Nat.zero_le h) (by simp [repunit3]) (by simp [repunit3])

private lemma levelOf''_pos_of_pos (h v : ℕ) (hv1 : 1 ≤ v) (hv2 : v < nTree h) :
    1 ≤ levelOf'' h v := by
  have hb := levelOf''_bounds h v hv2
  by_contra h0
  have heq : levelOf'' h v = 0 := by omega
  rw [heq] at hb
  simp [repunit3] at hb
  omega

private lemma levelOf''_leaf (h v : ℕ) (h1 : nInternal h ≤ v) (h2 : v < nTree h) :
    levelOf'' h v = h :=
  levelOf''_eq_of_bounds le_rfl h1 h2

private lemma levelOf''_internal_lt (h v : ℕ) (hv : v < nInternal h) :
    levelOf'' h v < h := by
  have hb := levelOf''_bounds h v (lt_trans hv (repunit3_strictMono'' (Nat.lt_succ_self h)))
  by_contra hge
  have heq : levelOf'' h v = h := by have := levelOf''_le h v; omega
  rw [heq] at hb
  simp only [nInternal] at hv
  omega

private lemma levelOf''_child (h v r : ℕ) (hv : v < nInternal h) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    levelOf'' h (3 * v + r) = levelOf'' h v + 1 := by
  have hlt : levelOf'' h v < h := levelOf''_internal_lt h v hv
  have hb := levelOf''_bounds h v (lt_trans hv (repunit3_strictMono'' (Nat.lt_succ_self h)))
  refine levelOf''_eq_of_bounds (Nat.succ_le_of_lt hlt) ?_ ?_
  · rw [show repunit3 (levelOf'' h v + 1) = 3 * repunit3 (levelOf'' h v) + 1 from rfl]; omega
  · rw [show repunit3 (levelOf'' h v + 1 + 1) = 3 * repunit3 (levelOf'' h v + 1) + 1 from rfl]; omega

/-- Exact midpoint of the consecutive leaf block below tree vertex `v` in `T_{3,h}`. -/
private def blockMid'' (h v : ℕ) : ℕ :=
  (v - repunit3 (levelOf'' h v)) * 3 ^ (h - levelOf'' h v) + repunit3 (h - levelOf'' h v)

private lemma blockMid''_bounds (h v : ℕ) (hv : v < nTree h) :
    repunit3 (h - levelOf'' h v) ≤ blockMid'' h v ∧
      blockMid'' h v + repunit3 (h - levelOf'' h v) < 3 ^ h := by
  have hb := levelOf''_bounds h v hv
  have hj : levelOf'' h v ≤ h := levelOf''_le h v
  set j := levelOf'' h v
  set k := h - j
  set idx := v - repunit3 j
  have hidx : idx + 1 ≤ 3 ^ j := by
    have hsucc := repunit3_succ_eq'' j
    omega
  have hrf := repunit3_formula'' k
  refine ⟨by unfold blockMid''; exact Nat.le_add_left _ _, ?_⟩
  have hcalc : blockMid'' h v + repunit3 k + 1 = (idx + 1) * 3 ^ k := by
    unfold blockMid''
    change idx * 3 ^ k + repunit3 k + repunit3 k + 1 = (idx + 1) * 3 ^ k
    linarith
  have hmul : (idx + 1) * 3 ^ k ≤ 3 ^ h := by
    calc (idx + 1) * 3 ^ k ≤ 3 ^ j * 3 ^ k := Nat.mul_le_mul_right _ hidx
      _ = 3 ^ (j + k) := (pow_add 3 j k).symm
      _ = 3 ^ h := by rw [show j + k = h by omega]
  omega

private lemma blockMid''_leaf (h w : ℕ) (h1 : nInternal h ≤ w) (h2 : w < nTree h) :
    blockMid'' h w = w - nInternal h := by
  unfold blockMid''
  rw [levelOf''_leaf h w h1 h2, Nat.sub_self, pow_zero, mul_one, repunit3, add_zero]
  rfl

private lemma blockMid''_child_one (h v : ℕ) (hv : v < nInternal h) :
    blockMid'' h (3 * v + 1) + 3 ^ (h - levelOf'' h v - 1) = blockMid'' h v := by
  have hlt := levelOf''_internal_lt h v hv
  have hb := levelOf''_bounds h v (lt_trans hv (repunit3_strictMono'' (Nat.lt_succ_self h)))
  set j := levelOf'' h v
  set k := h - j - 1
  have hkj : h - j = k + 1 := by omega
  have hkj1 : h - (j + 1) = k := by omega
  have hpos : 3 * v + 1 - repunit3 (j + 1) = 3 * (v - repunit3 j) := by
    rw [show repunit3 (j + 1) = 3 * repunit3 j + 1 from rfl]; omega
  unfold blockMid''
  rw [levelOf''_child h v 1 hv le_rfl (by omega)]
  change (3 * v + 1 - repunit3 (j + 1)) * 3 ^ (h - (j + 1)) + repunit3 (h - (j + 1)) + 3 ^ k =
    (v - repunit3 j) * 3 ^ (h - j) + repunit3 (h - j)
  rw [hpos, hkj1, hkj, pow_succ, repunit3_succ_eq'']
  ring

private lemma blockMid''_child_two (h v : ℕ) (hv : v < nInternal h) :
    blockMid'' h (3 * v + 2) = blockMid'' h v := by
  have hlt := levelOf''_internal_lt h v hv
  have hb := levelOf''_bounds h v (lt_trans hv (repunit3_strictMono'' (Nat.lt_succ_self h)))
  set j := levelOf'' h v
  set k := h - j - 1
  have hkj : h - j = k + 1 := by omega
  have hkj1 : h - (j + 1) = k := by omega
  have hpos : 3 * v + 2 - repunit3 (j + 1) = 3 * (v - repunit3 j) + 1 := by
    rw [show repunit3 (j + 1) = 3 * repunit3 j + 1 from rfl]; omega
  unfold blockMid''
  rw [levelOf''_child h v 2 hv (by omega) (by omega)]
  change (3 * v + 2 - repunit3 (j + 1)) * 3 ^ (h - (j + 1)) + repunit3 (h - (j + 1)) =
    (v - repunit3 j) * 3 ^ (h - j) + repunit3 (h - j)
  rw [hpos, hkj1, hkj, pow_succ, repunit3_succ_eq'']
  ring

private lemma blockMid''_child_three (h v : ℕ) (hv : v < nInternal h) :
    blockMid'' h (3 * v + 3) = blockMid'' h v + 3 ^ (h - levelOf'' h v - 1) := by
  have hlt := levelOf''_internal_lt h v hv
  have hb := levelOf''_bounds h v (lt_trans hv (repunit3_strictMono'' (Nat.lt_succ_self h)))
  set j := levelOf'' h v
  set k := h - j - 1
  have hkj : h - j = k + 1 := by omega
  have hkj1 : h - (j + 1) = k := by omega
  have hpos : 3 * v + 3 - repunit3 (j + 1) = 3 * (v - repunit3 j) + 2 := by
    rw [show repunit3 (j + 1) = 3 * repunit3 j + 1 from rfl]; omega
  unfold blockMid''
  rw [levelOf''_child h v 3 hv (by omega) le_rfl]
  change (3 * v + 3 - repunit3 (j + 1)) * 3 ^ (h - (j + 1)) + repunit3 (h - (j + 1)) =
    (v - repunit3 j) * 3 ^ (h - j) + repunit3 (h - j) + 3 ^ k
  rw [hpos, hkj1, hkj, pow_succ, repunit3_succ_eq'']
  ring

/- ## Section 2: Graph adjacency and exact vertex degrees of `ternaryTreeApex h` -/

private lemma ternaryTreeApex_adj'' (h : ℕ) (u v : Fin (nVerts h)) :
    (ternaryTreeApex h).Adj u v ↔
      (u.1 < nInternal h ∧ (v.1 = 3 * u.1 + 1 ∨ v.1 = 3 * u.1 + 2 ∨ v.1 = 3 * u.1 + 3)) ∨
      (v.1 < nInternal h ∧ (u.1 = 3 * v.1 + 1 ∨ u.1 = 3 * v.1 + 2 ∨ u.1 = 3 * v.1 + 3)) ∨
      (nInternal h ≤ u.1 ∧ u.1 < nTree h ∧ v.1 = nTree h) ∨
      (nInternal h ≤ v.1 ∧ v.1 < nTree h ∧ u.1 = nTree h) := by
  change (u ≠ v ∧ _) ↔ _
  constructor
  · rintro ⟨_, (h1 | h2) | (h3 | h4)⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr h4))
  · intro hor
    have hne : u ≠ v := by
      intro heq
      have hv : u.1 = v.1 := congrArg Fin.val heq
      rcases hor with ⟨_, h1 | h1 | h1⟩ | ⟨_, h1 | h1 | h1⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
    refine ⟨hne, ?_⟩
    rcases hor with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (Or.inr h3)
    · exact Or.inr (Or.inr h4)

private lemma degree_root'' (h : ℕ) (hh : 1 ≤ h) :
    (ternaryTreeApex h).degree ⟨0, by simp [nVerts]⟩ = 3 := by
  have hni : 1 ≤ nInternal h := by
    have := repunit3_mono'' hh; simpa [nInternal, repunit3] using this
  have hnt : 4 ≤ nTree h := by
    have : nTree h = 3 * nInternal h + 1 := rfl; omega
  let v0 : Fin (nVerts h) := ⟨0, by simp [nVerts]⟩
  let v1 : Fin (nVerts h) := ⟨1, by simp [nVerts]; omega⟩
  let v2 : Fin (nVerts h) := ⟨2, by simp [nVerts]; omega⟩
  let v3 : Fin (nVerts h) := ⟨3, by simp [nVerts]; omega⟩
  have hnf : (ternaryTreeApex h).neighborFinset v0 = {v1, v2, v3} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, v0, v1, v2, v3]
    rw [ternaryTreeApex_adj'']
    dsimp only
    constructor
    · intro hw
      rcases hw with ⟨_, h1 | h1 | h1⟩ | ⟨_, h1 | h1 | h1⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩ <;> omega
    · intro hw
      rcases hw with h1 | h1 | h1 <;> left <;> exact ⟨by omega, by omega⟩
  rw [SimpleGraph.degree, hnf]
  have h12 : v1 ≠ v2 := by simp [v1, v2]
  have h13 : v1 ≠ v3 := by simp [v1, v3]
  have h23 : v2 ≠ v3 := by simp [v2, v3]
  simp [h12, h13, h23]

private lemma degree_internal'' (h : ℕ) (u : Fin (nVerts h)) (hu1 : 1 ≤ u.1) (hu2 : u.1 < nInternal h) :
    (ternaryTreeApex h).degree u = 4 := by
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  let vp : Fin (nVerts h) := ⟨(u.1 - 1) / 3, by simp [nVerts]; omega⟩
  let vc1 : Fin (nVerts h) := ⟨3 * u.1 + 1, by simp [nVerts]; omega⟩
  let vc2 : Fin (nVerts h) := ⟨3 * u.1 + 2, by simp [nVerts]; omega⟩
  let vc3 : Fin (nVerts h) := ⟨3 * u.1 + 3, by simp [nVerts]; omega⟩
  have hnf : (ternaryTreeApex h).neighborFinset u = {vp, vc1, vc2, vc3} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, vp, vc1, vc2, vc3]
    rw [ternaryTreeApex_adj'']
    constructor
    · intro hw
      rcases hw with ⟨_, h1 | h1 | h1⟩ | ⟨_, h1 | h1 | h1⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩ <;> omega
    · intro hw
      rcases hw with h1 | h1 | h1 | h1
      · right; left; omega
      · left; omega
      · left; omega
      · left; omega
  rw [SimpleGraph.degree, hnf]
  have hne : vp ≠ vc1 ∧ vp ≠ vc2 ∧ vp ≠ vc3 ∧ vc1 ≠ vc2 ∧ vc1 ≠ vc3 ∧ vc2 ≠ vc3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff, vp, vc1, vc2, vc3] <;> omega
  simp [hne]

private lemma degree_leaf'' (h : ℕ) (hh : 1 ≤ h) (u : Fin (nVerts h))
    (hu1 : nInternal h ≤ u.1) (hu2 : u.1 < nTree h) :
    (ternaryTreeApex h).degree u = 2 := by
  have hni : 1 ≤ nInternal h := by
    have := repunit3_mono'' hh; simpa [nInternal, repunit3] using this
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  let vp : Fin (nVerts h) := ⟨(u.1 - 1) / 3, by simp [nVerts]; omega⟩
  let va : Fin (nVerts h) := ⟨nTree h, by simp [nVerts]⟩
  have hnf : (ternaryTreeApex h).neighborFinset u = {vp, va} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, vp, va]
    rw [ternaryTreeApex_adj'']
    constructor
    · intro hw
      rcases hw with ⟨h1, _⟩ | ⟨_, h1 | h1 | h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> omega
    · intro hw
      rcases hw with h1 | h1
      · right; left; omega
      · right; right; left; omega
  rw [SimpleGraph.degree, hnf]
  have hne : vp ≠ va := by simp [Fin.ext_iff, vp, va]; omega
  simp [hne]

private lemma degree_apex'' (h : ℕ) :
    (ternaryTreeApex h).degree ⟨nTree h, by simp [nVerts]⟩ = 3 ^ h := by
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  let va : Fin (nVerts h) := ⟨nTree h, by simp [nVerts]⟩
  have hnf : (ternaryTreeApex h).neighborFinset va =
      Finset.univ.filter (fun w : Fin (nVerts h) => nInternal h ≤ w.1 ∧ w.1 < nTree h) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, va]
    rw [ternaryTreeApex_adj'']
    dsimp only
    constructor
    · intro hw
      rcases hw with ⟨h1, _⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨_, h1, _⟩ | ⟨h1, h2, _⟩ <;> omega
    · rintro ⟨h1, h2⟩
      right; right; right; exact ⟨h1, h2, rfl⟩
  rw [SimpleGraph.degree, hnf]
  have hcard : (Finset.univ.filter (fun w : Fin (nVerts h) => nInternal h ≤ w.1 ∧ w.1 < nTree h)).card =
      (Finset.Ico (nInternal h) (nTree h)).card := by
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_Ico.2 hw
    · intro a _ b _ hab; exact Fin.ext hab
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, by simp [nVerts]; omega⟩, by simp [hk.1, hk.2], rfl⟩
  rw [hcard, Nat.card_Ico, nTree_sub_nInternal'']

/- ## Section 3: Overlapping-range radii `rad k` and middle offsets `midOffset k` -/

/-- Height-dependent radius `r_k`: `r_1 = r_2 = 1`, `r_{k+1} = 3^k + 1 - r_k` for `k ≥ 2`. -/
private def rad : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | k + 1 => 3 ^ k + 1 - rad k

private lemma rad_succ (k : ℕ) (hk : 2 ≤ k) : rad (k + 1) = 3 ^ k + 1 - rad k := by
  match k, hk with
  | _ + 2, _ => rfl

private lemma rad_bounds (k : ℕ) (hk : 3 ≤ k) : 9 ≤ rad k ∧ rad k ≤ 3 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2; decide
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨hlo, hhi⟩ := ih hk3
      rw [rad_succ k (by omega)]
      have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      have h3ge : 9 ≤ 3 ^ (k - 1) := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Nat.add_sub_cancel]
      omega

private lemma rad_add_pred (k : ℕ) (hk : 2 ≤ k) : rad (k + 1) + rad k = 3 ^ k + 1 := by
  rw [rad_succ k hk]
  by_cases hk2 : k = 2
  · subst hk2; decide
  · have hhi := (rad_bounds k (by omega)).2
    have hpow : 3 ^ (k - 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma rad_le_repunit3 (k : ℕ) (hk : 1 ≤ k) : rad k ≤ repunit3 k := by
  by_cases h1 : k = 1
  · subst h1; decide
  · by_cases h2 : k = 2
    · subst h2; decide
    · have hhi := (rad_bounds k (by omega)).2
      have hrf := repunit3_formula'' k
      have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      have h3ge : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ 3 (by omega)
      omega

private lemma two_mul_rad_add_one_le (k : ℕ) (hk : 1 ≤ k) : 2 * rad k + 1 ≤ 3 ^ k := by
  have hle := rad_le_repunit3 k hk
  have hrf := repunit3_formula'' k
  omega

private lemma four_mul_rad (k : ℕ) (hk : 2 ≤ k) :
    (4 : ℤ) * (rad k : ℤ) = (3 : ℤ) ^ k + 2 - 7 * (-1 : ℤ) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      change (4 : ℤ) * (rad 2 : ℤ) = (3 : ℤ) ^ 2 + 2 - 7 * (-1 : ℤ) ^ 2
      norm_num [rad]
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have hrec : (rad (k + 1) : ℤ) + (rad k : ℤ) = (3 : ℤ) ^ k + 1 := by
        exact_mod_cast rad_add_pred k hk2
      rw [pow_succ, pow_succ]
      linarith

/-- Middle-child offset at height `k`: `0` at `k = 1`, `2` at `k = 2`, and `b_k ∈ {0, 1}` for `k ≥ 3`. -/
private def midOffset (k : ℕ) : ℕ :=
  if k = 2 then 2 else if k % 2 = 0 then 1 else 0

private lemma midOffset_le_repunit3 (k : ℕ) (hk : 1 ≤ k) : midOffset k ≤ repunit3 k := by
  unfold midOffset
  split_ifs with h2 hev
  · subst h2; decide
  · have := repunit3_mono'' hk; simpa [repunit3] using this
  · omega

private lemma midOffset_ge3_le_one (k : ℕ) (hk : 3 ≤ k) : midOffset k ≤ 1 := by
  unfold midOffset
  have hne : k ≠ 2 := by omega
  simp only [hne, ↓reduceIte]
  split_ifs <;> omega

private lemma midOffset_succ_add (k : ℕ) (hk : 3 ≤ k) : midOffset (k + 1) + midOffset k = 1 := by
  unfold midOffset
  have h1 : k ≠ 2 := by omega
  have h2 : k + 1 ≠ 2 := by omega
  simp only [h1, h2, ↓reduceIte]
  split_ifs <;> omega

/- ## Section 4: Overlapping-range coloring, properness, and arc cover for `h ≥ 2` -/

/-- Exact natural-number color on a tree edge `(p, c)` with parent `p < nInternal h`. -/
private def treeEdgeColorNat (h p c : ℕ) : ℕ :=
  let k := h - levelOf'' h p
  let M := blockMid'' h p
  if c = 3 * p + 1 then M - rad k
  else if c = 3 * p + 2 then M + midOffset k
  else M + rad k

private lemma treeEdgeColorNat_lt (h p c : ℕ) (hp : p < nInternal h)
    (hchild : c = 3 * p + 1 ∨ c = 3 * p + 2 ∨ c = 3 * p + 3) :
    treeEdgeColorNat h p c < 3 ^ h := by
  have hp_lt : p < nTree h := lt_trans hp (repunit3_strictMono'' (Nat.lt_succ_self h))
  have hlt := levelOf''_internal_lt h p hp
  have hk1 : 1 ≤ h - levelOf'' h p := by omega
  obtain ⟨hlo, hhi⟩ := blockMid''_bounds h p hp_lt
  have hrad := rad_le_repunit3 (h - levelOf'' h p) hk1
  have hmid := midOffset_le_repunit3 (h - levelOf'' h p) hk1
  unfold treeEdgeColorNat
  rcases hchild with rfl | rfl | rfl
  · simp only [↓reduceIte]; omega
  · have hne : 3 * p + 2 ≠ 3 * p + 1 := by omega
    simp only [hne, ↓reduceIte]; omega
  · have hne1 : 3 * p + 3 ≠ 3 * p + 1 := by omega
    have hne2 : 3 * p + 3 ≠ 3 * p + 2 := by omega
    simp only [hne1, hne2, ↓reduceIte]; omega

/-- Overlapping-range proper `3^h`-edge coloring of `G_h = ternaryTreeApex h`. -/
private def overlapColor (h : ℕ) : Sym2 (Fin (nVerts h)) → Fin (3 ^ h) :=
  Sym2.lift ⟨fun a b =>
    let lo := min a.1 b.1
    let hi := max a.1 b.1
    if hi = nTree h then
      ⟨(lo - nInternal h + 1) % 3 ^ h, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
    else
      ⟨treeEdgeColorNat h lo hi % 3 ^ h, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩,
    by intro a b; simp [min_comm, max_comm]⟩

private lemma overlapColor_child (h : ℕ) (p c : Fin (nVerts h))
    (hp : p.1 < nInternal h)
    (hchild : c.1 = 3 * p.1 + 1 ∨ c.1 = 3 * p.1 + 2 ∨ c.1 = 3 * p.1 + 3) :
    (overlapColor h s(p, c)).1 = treeEdgeColorNat h p.1 c.1 := by
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  have hlt : p.1 < c.1 := by omega
  have hc_lt : c.1 < nTree h := by omega
  have hcol_lt := treeEdgeColorNat_lt h p.1 c.1 hp hchild
  unfold overlapColor
  simp only [Sym2.lift_mk, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
    ne_of_lt hc_lt, ↓reduceIte, Nat.mod_eq_of_lt hcol_lt]

private lemma overlapColor_parent (h : ℕ) (c p : Fin (nVerts h))
    (hp : p.1 < nInternal h)
    (hchild : c.1 = 3 * p.1 + 1 ∨ c.1 = 3 * p.1 + 2 ∨ c.1 = 3 * p.1 + 3) :
    (overlapColor h s(c, p)).1 = treeEdgeColorNat h p.1 c.1 := by
  rw [Sym2.eq_swap]
  exact overlapColor_child h p c hp hchild

private lemma overlapColor_apex (h : ℕ) (w va : Fin (nVerts h))
    (hw2 : w.1 < nTree h) (hva : va.1 = nTree h) :
    (overlapColor h s(w, va)).1 = (w.1 - nInternal h + 1) % 3 ^ h := by
  have h1 : max w.1 va.1 = nTree h := by rw [hva]; exact max_eq_right (le_of_lt hw2)
  have h2 : min w.1 va.1 = w.1 := by rw [hva]; exact min_eq_left (le_of_lt hw2)
  simp [overlapColor, h1, h2]

private lemma succ_mod_inj {D a b : ℕ} (ha : a < D) (hb : b < D)
    (heq : (a + 1) % D = (b + 1) % D) : a = b := by
  by_cases ha1 : a + 1 < D <;> by_cases hb1 : b + 1 < D
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
  · have hbD : b + 1 = D := by omega
    rw [Nat.mod_eq_of_lt ha1, hbD, Nat.mod_self] at heq; omega
  · have haD : a + 1 = D := by omega
    rw [haD, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
  · omega

private lemma succ_mod_ne_self {D a : ℕ} (hD : 2 ≤ D) (ha : a < D) :
    (a + 1) % D ≠ a := by
  by_cases ha1 : a + 1 < D
  · rw [Nat.mod_eq_of_lt ha1]; omega
  · have haD : a + 1 = D := by omega
    rw [haD, Nat.mod_self]; omega

/-- Parent-edge color at a leaf `u` equals its leaf index `u - nInternal h`. -/
private lemma treeEdgeColorNat_leaf (h p u : ℕ) (hp : p < nInternal h)
    (hu1 : nInternal h ≤ u) (hu2 : u < nTree h)
    (hchild : u = 3 * p + 1 ∨ u = 3 * p + 2 ∨ u = 3 * p + 3) :
    treeEdgeColorNat h p u = u - nInternal h := by
  have hlev_u : levelOf'' h u = h := levelOf''_leaf h u hu1 hu2
  have hlev_p : levelOf'' h p + 1 = h := by
    rcases hchild with rfl | rfl | rfl
    · rw [← levelOf''_child h p 1 hp le_rfl (by omega), hlev_u]
    · rw [← levelOf''_child h p 2 hp (by omega) (by omega), hlev_u]
    · rw [← levelOf''_child h p 3 hp (by omega) le_rfl, hlev_u]
  have hk_p : h - levelOf'' h p = 1 := by omega
  have hmu : blockMid'' h u = u - nInternal h := blockMid''_leaf h u hu1 hu2
  unfold treeEdgeColorNat
  rw [hk_p]
  rcases hchild with rfl | rfl | rfl
  · have hbm := blockMid''_child_one h p hp
    rw [hk_p] at hbm
    simp only [↓reduceIte, rad, Nat.sub_self, pow_zero] at hbm ⊢
    omega
  · have hbm := blockMid''_child_two h p hp
    simp [midOffset]
    omega
  · have hbm := blockMid''_child_three h p hp
    rw [hk_p] at hbm
    have hne1 : 3 * p + 3 ≠ 3 * p + 1 := by omega
    have hne2 : 3 * p + 3 ≠ 3 * p + 2 := by omega
    simp only [hne1, hne2, ↓reduceIte, rad, Nat.sub_self, pow_zero] at hbm ⊢
    omega

/-- Parent-edge color at an internal vertex `u` of height `1`:
`blockMid'' h u + 2` for left/middle child (`u % 3 ≠ 0`), and `blockMid'' h u - 2` (with `blockMid'' h u ≥ 7`)
for right child (`u % 3 = 0`). -/
private lemma treeEdgeColorNat_height1 (h p u : ℕ) (hp : p < nInternal h)
    (hu_k : h - levelOf'' h u = 1)
    (hchild : u = 3 * p + 1 ∨ u = 3 * p + 2 ∨ u = 3 * p + 3) :
    (u % 3 ≠ 0 ∧ treeEdgeColorNat h p u = blockMid'' h u + 2) ∨
    (u % 3 = 0 ∧ 7 ≤ blockMid'' h u ∧ treeEdgeColorNat h p u = blockMid'' h u - 2) := by
  have hlev_c : levelOf'' h u = levelOf'' h p + 1 := by
    rcases hchild with rfl | rfl | rfl
    · exact levelOf''_child h p 1 hp le_rfl (by omega)
    · exact levelOf''_child h p 2 hp (by omega) (by omega)
    · exact levelOf''_child h p 3 hp (by omega) le_rfl
  have hlt_p := levelOf''_internal_lt h p hp
  have hk_p : h - levelOf'' h p = 2 := by omega
  have hp_lt : p < nTree h := lt_trans hp (repunit3_strictMono'' (Nat.lt_succ_self h))
  have hmp_lo : 4 ≤ blockMid'' h p := by
    have := (blockMid''_bounds h p hp_lt).1
    rw [hk_p] at this
    simpa [repunit3] using this
  unfold treeEdgeColorNat
  rw [hk_p]
  rcases hchild with rfl | rfl | rfl
  · left
    have hbm := blockMid''_child_one h p hp
    rw [hk_p] at hbm
    simp only [↓reduceIte, rad] at hbm ⊢
    exact ⟨by omega, by omega⟩
  · left
    have hbm := blockMid''_child_two h p hp
    have hne : 3 * p + 2 ≠ 3 * p + 1 := by omega
    simp only [hne, ↓reduceIte, midOffset]
    exact ⟨by omega, by omega⟩
  · right
    have hbm := blockMid''_child_three h p hp
    rw [hk_p] at hbm
    have hne1 : 3 * p + 3 ≠ 3 * p + 1 := by omega
    have hne2 : 3 * p + 3 ≠ 3 * p + 2 := by omega
    simp only [hne1, hne2, ↓reduceIte, rad] at hbm ⊢
    exact ⟨by omega, by omega, by omega⟩

/-- Parent-edge color at an internal vertex `u` of height `2` always equals `blockMid'' h u`. -/
private lemma treeEdgeColorNat_height2 (h p u : ℕ) (hp : p < nInternal h)
    (hu_k : h - levelOf'' h u = 2)
    (hchild : u = 3 * p + 1 ∨ u = 3 * p + 2 ∨ u = 3 * p + 3) :
    treeEdgeColorNat h p u = blockMid'' h u := by
  have hlev_c : levelOf'' h u = levelOf'' h p + 1 := by
    rcases hchild with rfl | rfl | rfl
    · exact levelOf''_child h p 1 hp le_rfl (by omega)
    · exact levelOf''_child h p 2 hp (by omega) (by omega)
    · exact levelOf''_child h p 3 hp (by omega) le_rfl
  have hlt_p := levelOf''_internal_lt h p hp
  have hk_p : h - levelOf'' h p = 3 := by omega
  unfold treeEdgeColorNat
  rw [hk_p]
  rcases hchild with rfl | rfl | rfl
  · have hbm := blockMid''_child_one h p hp
    rw [hk_p] at hbm
    simp only [↓reduceIte, rad] at hbm ⊢
    omega
  · have hbm := blockMid''_child_two h p hp
    simp [midOffset]
    omega
  · have hbm := blockMid''_child_three h p hp
    rw [hk_p] at hbm
    have hne1 : 3 * p + 3 ≠ 3 * p + 1 := by omega
    have hne2 : 3 * p + 3 ≠ 3 * p + 2 := by omega
    simp only [hne1, hne2, ↓reduceIte, rad] at hbm ⊢
    omega

/-- Parent-edge color at an internal vertex `u` of height `k ≥ 3` equals one of
`M + rad k - 1`, `M + midOffset (k + 1)`, or `M + 1 - rad k`. -/
private lemma treeEdgeColorNat_height_ge3 (h p u : ℕ) (hp : p < nInternal h)
    (hu_k : 3 ≤ h - levelOf'' h u)
    (hchild : u = 3 * p + 1 ∨ u = 3 * p + 2 ∨ u = 3 * p + 3) :
    let k := h - levelOf'' h u
    let M := blockMid'' h u
    treeEdgeColorNat h p u = M + rad k - 1 ∨
    treeEdgeColorNat h p u = M + midOffset (k + 1) ∨
    treeEdgeColorNat h p u = M + 1 - rad k := by
  have hlev_c : levelOf'' h u = levelOf'' h p + 1 := by
    rcases hchild with rfl | rfl | rfl
    · exact levelOf''_child h p 1 hp le_rfl (by omega)
    · exact levelOf''_child h p 2 hp (by omega) (by omega)
    · exact levelOf''_child h p 3 hp (by omega) le_rfl
  have hlt_p := levelOf''_internal_lt h p hp
  set k := h - levelOf'' h u
  have hk_p : h - levelOf'' h p = k + 1 := by omega
  have hrad_rec : rad (k + 1) + rad k = 3 ^ k + 1 := rad_add_pred k (by omega)
  have hrad_lo : 9 ≤ rad k := (rad_bounds k hu_k).1
  have hu_lt : u < nTree h := by
    have hnt : nTree h = 3 * nInternal h + 1 := rfl
    omega
  have hmu_lo : rad k ≤ blockMid'' h u :=
    le_trans (rad_le_repunit3 k (by omega)) (blockMid''_bounds h u hu_lt).1
  unfold treeEdgeColorNat
  rw [hk_p]
  rcases hchild with rfl | rfl | rfl
  · left
    have hbm := blockMid''_child_one h p hp
    rw [hk_p, Nat.add_sub_cancel] at hbm
    simp only [↓reduceIte]
    omega
  · right; left
    have hbm := blockMid''_child_two h p hp
    have hne : 3 * p + 2 ≠ 3 * p + 1 := by omega
    simp only [hne, ↓reduceIte]
    omega
  · right; right
    have hbm := blockMid''_child_three h p hp
    rw [hk_p, Nat.add_sub_cancel] at hbm
    have hne1 : 3 * p + 3 ≠ 3 * p + 1 := by omega
    have hne2 : 3 * p + 3 ≠ 3 * p + 2 := by omega
    simp only [hne1, hne2, ↓reduceIte]
    omega

/-- Properness of `overlapColor h` for every `h ≥ 2`. -/
private lemma overlapColor_proper (h : ℕ) (hh : 2 ≤ h) :
    IsProperEdgeColoring (ternaryTreeApex h) (overlapColor h) := by
  have hD9 : 9 ≤ 3 ^ h := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
  intro u v w huv huw hvw hcol
  have hval : (overlapColor h s(u, v)).1 = (overlapColor h s(u, w)).1 := congrArg Fin.val hcol
  have hne : v.1 ≠ w.1 := fun e => hvw (Fin.ext e)
  rw [ternaryTreeApex_adj''] at huv huw
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  by_cases hua : u.1 = nTree h
  · -- Apex: distinct leaves `v, w` receive distinct colors `(leafIdx + 1) % 3^h`
    have hv : nInternal h ≤ v.1 ∧ v.1 < nTree h := by
      rcases huv with ⟨h1, _⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨_, h1, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have hw : nInternal h ≤ w.1 ∧ w.1 < nTree h := by
      rcases huw with ⟨h1, _⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨_, h1, _⟩ | ⟨h1, h2, _⟩ <;> omega
    rw [Sym2.eq_swap, overlapColor_apex h v u hv.2 hua] at hval
    rw [Sym2.eq_swap, overlapColor_apex h w u hw.2 hua] at hval
    have hv_sub : v.1 - nInternal h < 3 ^ h := by have := nTree_sub_nInternal'' h; omega
    have hw_sub : w.1 - nInternal h < 3 ^ h := by have := nTree_sub_nInternal'' h; omega
    have := succ_mod_inj hv_sub hw_sub hval
    omega
  · by_cases hul : nInternal h ≤ u.1
    · -- Leaf `u`: parent color `i` vs apex color `(i + 1) % 3^h`
      have hu_lt : u.1 < nTree h := by have := u.2; simp only [nVerts] at this; omega
      have hnb : ∀ x : Fin (nVerts h), (ternaryTreeApex h).Adj u x →
          x.1 = nTree h ∨ (x.1 < nInternal h ∧
            (u.1 = 3 * x.1 + 1 ∨ u.1 = 3 * x.1 + 2 ∨ u.1 = 3 * x.1 + 3)) := by
        intro x hx
        rw [ternaryTreeApex_adj''] at hx
        rcases hx with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h4⟩
        · omega
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl h3
        · omega
      have hvb := hnb v ((ternaryTreeApex_adj'' h u v).2 huv)
      have hwb := hnb w ((ternaryTreeApex_adj'' h u w).2 huw)
      have hleaf_case : ∀ (va vp : Fin (nVerts h)),
          va.1 = nTree h →
          (vp.1 < nInternal h ∧ (u.1 = 3 * vp.1 + 1 ∨ u.1 = 3 * vp.1 + 2 ∨ u.1 = 3 * vp.1 + 3)) →
          (overlapColor h s(u, va)).1 ≠ (overlapColor h s(u, vp)).1 := by
        intro va vp hva ⟨hvp1, hvp2⟩
        rw [overlapColor_apex h u va hu_lt hva, overlapColor_parent h u vp hvp1 hvp2,
          treeEdgeColorNat_leaf h vp.1 u.1 hvp1 hul hu_lt hvp2]
        have hlt_sub : u.1 - nInternal h < 3 ^ h := by have := nTree_sub_nInternal'' h; omega
        exact succ_mod_ne_self (by omega) hlt_sub
      rcases hvb with hva | hvp <;> rcases hwb with hwa | hwp
      · omega
      · exact hleaf_case v w hva hwp hval
      · exact hleaf_case w v hwa hvp hval.symm
      · rcases hvp with ⟨_, h1 | h1 | h1⟩ <;> rcases hwp with ⟨_, h2 | h2 | h2⟩ <;> omega
    · -- Internal vertex `u`: compare exact natural-number colors at height `k = h - levelOf'' h u`
      have hu_int : u.1 < nInternal h := by omega
      have hu_lt : u.1 < nTree h := lt_trans hu_int (repunit3_strictMono'' (Nat.lt_succ_self h))
      set k := h - levelOf'' h u.1
      set M := blockMid'' h u.1
      have hk1 : 1 ≤ k := by have := levelOf''_internal_lt h u.1 hu_int; omega
      have hM_lo : repunit3 k ≤ M := (blockMid''_bounds h u.1 hu_lt).1
      -- Classify each incident color at `u` as a branch tag + value
      have htag : ∀ x : Fin (nVerts h), (ternaryTreeApex h).Adj u x →
          (x.1 = 3 * u.1 + 1 ∧ (overlapColor h s(u, x)).1 = M - rad k) ∨
          (x.1 = 3 * u.1 + 2 ∧ (overlapColor h s(u, x)).1 = M + midOffset k) ∨
          (x.1 = 3 * u.1 + 3 ∧ (overlapColor h s(u, x)).1 = M + rad k) ∨
          (x.1 < nInternal h ∧
            (u.1 = 3 * x.1 + 1 ∨ u.1 = 3 * x.1 + 2 ∨ u.1 = 3 * x.1 + 3) ∧
            (overlapColor h s(u, x)).1 = treeEdgeColorNat h x.1 u.1) := by
        intro x hx
        rw [ternaryTreeApex_adj''] at hx
        rcases hx with ⟨_, h1 | h2 | h3⟩ | ⟨hx1, hx2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
        · left
          refine ⟨h1, ?_⟩
          rw [overlapColor_child h u x hu_int (Or.inl h1)]
          simp [treeEdgeColorNat, h1, k, M]
        · right; left
          refine ⟨h2, ?_⟩
          rw [overlapColor_child h u x hu_int (Or.inr (Or.inl h2))]
          simp [treeEdgeColorNat, h2, k, M]
        · right; right; left
          refine ⟨h3, ?_⟩
          rw [overlapColor_child h u x hu_int (Or.inr (Or.inr h3))]
          simp [treeEdgeColorNat, h3, k, M]
        · right; right; right
          exact ⟨hx1, hx2, overlapColor_parent h u x hx1 hx2⟩
        · omega
        · omega
      have htv := htag v ((ternaryTreeApex_adj'' h u v).2 huv)
      have htw := htag w ((ternaryTreeApex_adj'' h u w).2 huw)
      -- Helper: child vs child distinctness
      have hchild_ne : M - rad k ≠ M + midOffset k ∧
          M - rad k ≠ M + rad k ∧
          M + midOffset k ≠ M + rad k := by
        by_cases hk1e : k = 1
        · rw [hk1e] at hM_lo ⊢
          simp [repunit3, rad, midOffset] at hM_lo ⊢; omega
        · by_cases hk2e : k = 2
          · rw [hk2e] at hM_lo ⊢
            simp [repunit3, rad, midOffset] at hM_lo ⊢; omega
          · have hrad_lo : 9 ≤ rad k := (rad_bounds k (by omega)).1
            have hrad_le : rad k ≤ M := le_trans (rad_le_repunit3 k hk1) hM_lo
            have hmid_le : midOffset k ≤ 1 := midOffset_ge3_le_one k (by omega)
            omega
      -- Helper: parent color differs from all three child colors
      have hpar_ne : ∀ p : Fin (nVerts h), p.1 < nInternal h →
          (u.1 = 3 * p.1 + 1 ∨ u.1 = 3 * p.1 + 2 ∨ u.1 = 3 * p.1 + 3) →
          treeEdgeColorNat h p.1 u.1 ≠ M - rad k ∧
          treeEdgeColorNat h p.1 u.1 ≠ M + midOffset k ∧
          treeEdgeColorNat h p.1 u.1 ≠ M + rad k := by
        intro p hp1 hp2
        by_cases hk1e : k = 1
        · have hpc := treeEdgeColorNat_height1 h p.1 u.1 hp1 hk1e hp2
          rw [hk1e] at hM_lo ⊢
          simp [repunit3, rad, midOffset] at hM_lo ⊢
          rcases hpc with ⟨_, hEq⟩ | ⟨_, hM7, hEq⟩ <;> omega
        · by_cases hk2e : k = 2
          · have hpc := treeEdgeColorNat_height2 h p.1 u.1 hp1 hk2e hp2
            rw [hk2e] at hM_lo ⊢
            simp [repunit3, rad, midOffset] at hM_lo ⊢
            omega
          · have hk3 : 3 ≤ k := by omega
            have hpc := treeEdgeColorNat_height_ge3 h p.1 u.1 hp1 hk3 hp2
            have hrad_lo : 9 ≤ rad k := (rad_bounds k hk3).1
            have hrad_le : rad k ≤ M := le_trans (rad_le_repunit3 k hk1) hM_lo
            have hmid_le : midOffset k ≤ 1 := midOffset_ge3_le_one k hk3
            have hmid_sum : midOffset (k + 1) + midOffset k = 1 := midOffset_succ_add k hk3
            change treeEdgeColorNat h p.1 u.1 = M + rad k - 1 ∨
              treeEdgeColorNat h p.1 u.1 = M + midOffset (k + 1) ∨
              treeEdgeColorNat h p.1 u.1 = M + 1 - rad k at hpc
            rcases hpc with hEq | hEq | hEq <;> omega
      rcases htv with ⟨hv1, hvC⟩ | ⟨hv2, hvC⟩ | ⟨hv3, hvC⟩ | ⟨hvp1, hvp2, hvC⟩ <;>
        rcases htw with ⟨hw1, hwC⟩ | ⟨hw2, hwC⟩ | ⟨hw3, hwC⟩ | ⟨hwp1, hwp2, hwC⟩
      · omega
      · exact hchild_ne.1 (by omega)
      · exact hchild_ne.2.1 (by omega)
      · exact (hpar_ne w hwp1 hwp2).1 (by omega)
      · exact hchild_ne.1 (by omega)
      · omega
      · exact hchild_ne.2.2 (by omega)
      · exact (hpar_ne w hwp1 hwp2).2.1 (by omega)
      · exact hchild_ne.2.1 (by omega)
      · exact hchild_ne.2.2 (by omega)
      · omega
      · exact (hpar_ne w hwp1 hwp2).2.2 (by omega)
      · exact (hpar_ne v hvp1 hvp2).1 (by omega)
      · exact (hpar_ne v hvp1 hvp2).2.1 (by omega)
      · exact (hpar_ne v hvp1 hvp2).2.2 (by omega)
      · rcases hvp2 with h1 | h1 | h1 <;> rcases hwp2 with h2 | h2 | h2 <;> omega

/-- Arc start for each vertex `v` in the overlapping-range coloring (`h ≥ 2`). -/
private def overlapStart (h : ℕ) (v : Fin (nVerts h)) : ℕ :=
  if v.1 = nTree h then 0
  else if nInternal h ≤ v.1 then v.1 - nInternal h
  else
    let k := h - levelOf'' h v.1
    let M := blockMid'' h v.1
    if k = 1 then
      if v.1 % 3 = 0 then M - 2 else M - 1
    else if k = 2 then
      M - 1
    else
      M - rad k

/-- Arc length for each vertex `v` in the overlapping-range coloring (`h ≥ 2`). -/
private def overlapLen (h : ℕ) (v : Fin (nVerts h)) : ℕ :=
  if v.1 = nTree h then 3 ^ h
  else if nInternal h ≤ v.1 then 2
  else
    let k := h - levelOf'' h v.1
    if k ≤ 2 then 4
    else 2 * rad k + 1

private lemma overlapLen_le (h : ℕ) (hh : 2 ≤ h) (v : Fin (nVerts h)) :
    overlapLen h v ≤ 3 ^ h := by
  have hD9 : 9 ≤ 3 ^ h := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
  unfold overlapLen
  dsimp only
  split_ifs with hva hvl hk2
  · exact le_rfl
  · omega
  · omega
  · have hlt := levelOf''_internal_lt h v.1 (by omega)
    have hrad := two_mul_rad_add_one_le (h - levelOf'' h v.1) (by omega)
    have hpow : 3 ^ (h - levelOf'' h v.1) ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma arc_mem_of_bounds {D st ln x : ℕ} (hx : x < D) (h1 : st ≤ x) (h2 : x < st + ln) :
    ∃ j < ln, x = (st + j) % D :=
  ⟨x - st, by omega, by rw [Nat.add_sub_cancel' h1, Nat.mod_eq_of_lt hx]⟩

private lemma overlap_arc_cover (h : ℕ) (hh : 2 ≤ h) :
    ∀ v u : Fin (nVerts h), (ternaryTreeApex h).Adj v u →
      ∃ j < overlapLen h v, (overlapColor h s(v, u)).1 = (overlapStart h v + j) % 3 ^ h := by
  intro v u hvu
  rw [ternaryTreeApex_adj''] at hvu
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  by_cases hva : v.1 = nTree h
  · -- Apex: full palette `[0, 3^h)`
    refine ⟨(overlapColor h s(v, u)).1, ?_, ?_⟩
    · simp only [overlapLen, hva, ↓reduceIte]; exact (overlapColor h s(v, u)).2
    · simp only [overlapStart, hva, ↓reduceIte, zero_add,
        Nat.mod_eq_of_lt (overlapColor h s(v, u)).2]
  · by_cases hvl : nInternal h ≤ v.1
    · -- Leaf `v`: arc `[i, i + 2)` covers parent color `i` and apex color `(i + 1) % 3^h`
      have hv_lt : v.1 < nTree h := by have := v.2; simp only [nVerts] at this; omega
      have hsub : v.1 - nInternal h < 3 ^ h := by have := nTree_sub_nInternal'' h; omega
      rcases hvu with ⟨h1, _⟩ | ⟨hu1, hu2⟩ | ⟨_, _, hu3⟩ | ⟨_, _, h1⟩
      · omega
      · refine ⟨0, by simp [overlapLen, hva, hvl], ?_⟩
        rw [overlapColor_parent h v u hu1 hu2, treeEdgeColorNat_leaf h u.1 v.1 hu1 hvl hv_lt hu2]
        simp [overlapStart, hva, hvl, Nat.mod_eq_of_lt hsub]
      · refine ⟨1, by simp [overlapLen, hva, hvl], ?_⟩
        rw [overlapColor_apex h v u hv_lt hu3]
        simp [overlapStart, hva, hvl]
      · omega
    · -- Internal vertex `v`: every incident color lies directly inside `[start, start + len) ⊆ [0, 3^h)`
      have hv_int : v.1 < nInternal h := by omega
      have hv_lt : v.1 < nTree h := lt_trans hv_int (repunit3_strictMono'' (Nat.lt_succ_self h))
      set k := h - levelOf'' h v.1
      set M := blockMid'' h v.1
      have hk1 : 1 ≤ k := by have := levelOf''_internal_lt h v.1 hv_int; omega
      obtain ⟨hM_lo, _⟩ := blockMid''_bounds h v.1 hv_lt
      change repunit3 k ≤ M at hM_lo
      have hcol_lt : (overlapColor h s(v, u)).1 < 3 ^ h := (overlapColor h s(v, u)).2
      by_cases hk1e : k = 1
      · -- Height 1 (always non-root since `h ≥ 2`): `len = 4`
        have hln : overlapLen h v = 4 := by
          simp [overlapLen, hva, hvl, show h - levelOf'' h v.1 ≤ 2 by omega]
        have hM1 : 1 ≤ M := by rw [hk1e] at hM_lo; simpa [repunit3] using hM_lo
        have hv_pos : 1 ≤ v.1 := by
          by_contra h0
          have hv0 : v.1 = 0 := by omega
          have hlev0 : levelOf'' h v.1 = 0 := by rw [hv0]; exact levelOf''_zero h
          omega
        -- When `v.1 % 3 = 0`, `v` is a right child of a height-2 parent, so `M ≥ 7`
        have hM_right : v.1 % 3 = 0 → 7 ≤ M := by
          intro hmod0
          let p := (v.1 - 1) / 3
          have hp_lt : p < nInternal h := by omega
          have hvp3 : v.1 = 3 * p + 3 := by omega
          have hpc := treeEdgeColorNat_height1 h p v.1 hp_lt hk1e (Or.inr (Or.inr hvp3))
          rcases hpc with ⟨hne0, _⟩ | ⟨_, hM7, _⟩
          · exact absurd hmod0 hne0
          · exact hM7
        have hst_mod0 : v.1 % 3 = 0 → overlapStart h v = M - 2 := fun h0 => by
          simp [overlapStart, hva, hvl, show h - levelOf'' h v.1 = 1 from hk1e, h0, M]
        have hst_mod_ne : v.1 % 3 ≠ 0 → overlapStart h v = M - 1 := fun hne0 => by
          simp [overlapStart, hva, hvl, show h - levelOf'' h v.1 = 1 from hk1e, hne0, M]
        rcases hvu with ⟨_, hu1 | hu2 | hu3⟩ | ⟨hu1, hu2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
        · -- Left child: color `M - 1`
          rw [overlapColor_child h v u hv_int (Or.inl hu1)]
          have hEq : treeEdgeColorNat h v.1 u.1 = M - 1 := by
            simp [treeEdgeColorNat, hu1, show h - levelOf'' h v.1 = 1 from hk1e, rad, M]
          refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inl hu1)]; exact hcol_lt) ?_ ?_
          · by_cases h0 : v.1 % 3 = 0
            · have := hM_right h0; rw [hst_mod0 h0, hEq]; omega
            · rw [hst_mod_ne h0, hEq]
          · by_cases h0 : v.1 % 3 = 0
            · have := hM_right h0; rw [hst_mod0 h0, hln, hEq]; omega
            · rw [hst_mod_ne h0, hln, hEq]; omega
        · -- Middle child: color `M`
          rw [overlapColor_child h v u hv_int (Or.inr (Or.inl hu2))]
          have hEq : treeEdgeColorNat h v.1 u.1 = M := by
            simp [treeEdgeColorNat, hu2, show h - levelOf'' h v.1 = 1 from hk1e, midOffset, M]
          refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inr (Or.inl hu2))]; exact hcol_lt) ?_ ?_
          · by_cases h0 : v.1 % 3 = 0
            · rw [hst_mod0 h0, hEq]; omega
            · rw [hst_mod_ne h0, hEq]; omega
          · by_cases h0 : v.1 % 3 = 0
            · have := hM_right h0; rw [hst_mod0 h0, hln, hEq]; omega
            · rw [hst_mod_ne h0, hln, hEq]; omega
        · -- Right child: color `M + 1`
          rw [overlapColor_child h v u hv_int (Or.inr (Or.inr hu3))]
          have hEq : treeEdgeColorNat h v.1 u.1 = M + 1 := by
            simp [treeEdgeColorNat, hu3, show h - levelOf'' h v.1 = 1 from hk1e, rad, M]
          refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inr (Or.inr hu3))]; exact hcol_lt) ?_ ?_
          · by_cases h0 : v.1 % 3 = 0
            · rw [hst_mod0 h0, hEq]; omega
            · rw [hst_mod_ne h0, hEq]; omega
          · by_cases h0 : v.1 % 3 = 0
            · have := hM_right h0; rw [hst_mod0 h0, hln, hEq]; omega
            · rw [hst_mod_ne h0, hln, hEq]; omega
        · -- Parent edge at height 1
          rw [overlapColor_parent h v u hu1 hu2]
          have hpc := treeEdgeColorNat_height1 h u.1 v.1 hu1 hk1e hu2
          refine arc_mem_of_bounds (by rw [← overlapColor_parent h v u hu1 hu2]; exact hcol_lt) ?_ ?_
          · rcases hpc with ⟨hne0, hEq⟩ | ⟨h0, hM7, hEq⟩
            · rw [hst_mod_ne hne0, hEq]; omega
            · rw [hst_mod0 h0, hEq]
          · rcases hpc with ⟨hne0, hEq⟩ | ⟨h0, hM7, hEq⟩
            · rw [hst_mod_ne hne0, hln, hEq]; omega
            · rw [hst_mod0 h0, hln, hEq]; omega
        · omega
        · omega
      · by_cases hk2e : k = 2
        · -- Height 2: `start = M - 1`, `len = 4`
          have hst : overlapStart h v = M - 1 := by
            simp [overlapStart, hva, hvl, show h - levelOf'' h v.1 = 2 from hk2e, M]
          have hln : overlapLen h v = 4 := by
            simp [overlapLen, hva, hvl, show h - levelOf'' h v.1 ≤ 2 by omega]
          have hM4 : 4 ≤ M := by rw [hk2e] at hM_lo; simpa [repunit3] using hM_lo
          rcases hvu with ⟨_, hu1 | hu2 | hu3⟩ | ⟨hu1, hu2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
          · rw [overlapColor_child h v u hv_int (Or.inl hu1)]
            have hEq : treeEdgeColorNat h v.1 u.1 = M - 1 := by
              simp [treeEdgeColorNat, hu1, show h - levelOf'' h v.1 = 2 from hk2e, rad, M]
            refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inl hu1)]; exact hcol_lt)
              (by omega) (by omega)
          · rw [overlapColor_child h v u hv_int (Or.inr (Or.inl hu2))]
            have hEq : treeEdgeColorNat h v.1 u.1 = M + 2 := by
              simp [treeEdgeColorNat, hu2, show h - levelOf'' h v.1 = 2 from hk2e, midOffset, M]
            refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inr (Or.inl hu2))]; exact hcol_lt)
              (by omega) (by omega)
          · rw [overlapColor_child h v u hv_int (Or.inr (Or.inr hu3))]
            have hEq : treeEdgeColorNat h v.1 u.1 = M + 1 := by
              simp [treeEdgeColorNat, hu3, show h - levelOf'' h v.1 = 2 from hk2e, rad, M]
            refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inr (Or.inr hu3))]; exact hcol_lt)
              (by omega) (by omega)
          · rw [overlapColor_parent h v u hu1 hu2]
            have hEq := treeEdgeColorNat_height2 h u.1 v.1 hu1 hk2e hu2
            refine arc_mem_of_bounds (by rw [← overlapColor_parent h v u hu1 hu2]; exact hcol_lt)
              (by omega) (by omega)
          · omega
          · omega
        · -- Height `k ≥ 3`: `start = M - rad k`, `len = 2 * rad k + 1`
          have hk3 : 3 ≤ k := by omega
          have hst : overlapStart h v = M - rad k := by
            simp [overlapStart, hva, hvl, show h - levelOf'' h v.1 ≠ 1 by omega,
              show h - levelOf'' h v.1 ≠ 2 by omega, k, M]
          have hln : overlapLen h v = 2 * rad k + 1 := by
            simp [overlapLen, hva, hvl, show ¬ h - levelOf'' h v.1 ≤ 2 by omega, k]
          have hrad_lo : 9 ≤ rad k := (rad_bounds k hk3).1
          have hrad_le : rad k ≤ M := le_trans (rad_le_repunit3 k hk1) hM_lo
          have hmid_le : midOffset k ≤ 1 := midOffset_ge3_le_one k hk3
          rcases hvu with ⟨_, hu1 | hu2 | hu3⟩ | ⟨hu1, hu2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
          · rw [overlapColor_child h v u hv_int (Or.inl hu1)]
            have hEq : treeEdgeColorNat h v.1 u.1 = M - rad k := by
              simp [treeEdgeColorNat, hu1, k, M]
            refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inl hu1)]; exact hcol_lt)
              (by omega) (by omega)
          · rw [overlapColor_child h v u hv_int (Or.inr (Or.inl hu2))]
            have hEq : treeEdgeColorNat h v.1 u.1 = M + midOffset k := by
              simp [treeEdgeColorNat, hu2, k, M]
            refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inr (Or.inl hu2))]; exact hcol_lt)
              (by omega) (by omega)
          · rw [overlapColor_child h v u hv_int (Or.inr (Or.inr hu3))]
            have hEq : treeEdgeColorNat h v.1 u.1 = M + rad k := by
              simp [treeEdgeColorNat, hu3, k, M]
            refine arc_mem_of_bounds (by rw [← overlapColor_child h v u hv_int (Or.inr (Or.inr hu3))]; exact hcol_lt)
              (by omega) (by omega)
          · rw [overlapColor_parent h v u hu1 hu2]
            have hpc := treeEdgeColorNat_height_ge3 h u.1 v.1 hu1 hk3 hu2
            have hmid_next : midOffset (k + 1) ≤ 1 := midOffset_ge3_le_one (k + 1) (by omega)
            change treeEdgeColorNat h u.1 v.1 = M + rad k - 1 ∨
              treeEdgeColorNat h u.1 v.1 = M + midOffset (k + 1) ∨
              treeEdgeColorNat h u.1 v.1 = M + 1 - rad k at hpc
            refine arc_mem_of_bounds (by rw [← overlapColor_parent h v u hu1 hu2]; exact hcol_lt) ?_ ?_
            · rcases hpc with hEq | hEq | hEq <;> omega
            · rcases hpc with hEq | hEq | hEq <;> omega
          · omega
          · omega

/- ## Section 5: Exact counting formula `72 * U_h = (36h - 73) * 3^h + 144 - 63 * (-1)^h` -/

/-- Exact total excess `U_h = 1 + ∑_{j=0}^{h-3} 3^j (2 r_{h - j} - 3)` for `h ≥ 2`. -/
private def exactUpperSum (h : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range (h - 2), 3 ^ j * (2 * rad (h - j) - 3)

private lemma exactUpperSum_succ (h : ℕ) (hh : 2 ≤ h) :
    exactUpperSum (h + 1) + 5 = 3 * exactUpperSum h + 2 * rad (h + 1) := by
  unfold exactUpperSum
  have hr : h + 1 - 2 = (h - 2) + 1 := by omega
  rw [hr, Finset.sum_range_succ']
  have hshift :
      ∑ j ∈ Finset.range (h - 2), 3 ^ (j + 1) * (2 * rad (h + 1 - (j + 1)) - 3) =
      3 * ∑ j ∈ Finset.range (h - 2), 3 ^ j * (2 * rad (h - j) - 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  rw [hshift]
  have hrad_ge : 9 ≤ rad (h + 1) := (rad_bounds (h + 1) (by omega)).1
  simp only [pow_zero, one_mul, Nat.sub_zero]
  omega

private lemma exactUpperSum_closed (h : ℕ) (hh : 2 ≤ h) :
    (72 : ℤ) * (exactUpperSum h : ℤ) =
      (36 * (h : ℤ) - 73) * (3 : ℤ) ^ h + 144 - 63 * (-1 : ℤ) ^ h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases h1 : h = 1
    · subst h1
      have hU2 : exactUpperSum 2 = 1 := by simp [exactUpperSum]
      rw [hU2]
      norm_num
    · have hh2 : 2 ≤ h := by omega
      have hih := ih hh2
      have hrec : (exactUpperSum (h + 1) : ℤ) + 5 =
          3 * (exactUpperSum h : ℤ) + 2 * (rad (h + 1) : ℤ) := by
        exact_mod_cast exactUpperSum_succ h hh2
      have hrad := four_mul_rad (h + 1) (by omega)
      push_cast
      rw [pow_succ, pow_succ] at hrad ⊢
      linarith

/-- Grouping vertices of `Ico 0 (repunit3 m)` by depth `j ∈ Finset.range m`. -/
private lemma sum_range_repunit3_by_level (h m : ℕ) (hm : m ≤ h) (f : ℕ → ℕ) :
    ∑ v ∈ Finset.range (repunit3 m), f (levelOf'' h v) =
    ∑ j ∈ Finset.range m, 3 ^ j * f j := by
  induction m with
  | zero => simp [repunit3]
  | succ m ih =>
    have hih := ih (by omega)
    have hle : repunit3 m ≤ repunit3 (m + 1) := repunit3_mono'' (Nat.le_succ m)
    rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le (repunit3 m)) hle,
        Nat.Ico_zero_eq_range, hih, Finset.sum_range_succ]
    congr 1
    have hcongr :
        ∑ v ∈ Finset.Ico (repunit3 m) (repunit3 (m + 1)), f (levelOf'' h v) =
        ∑ _v ∈ Finset.Ico (repunit3 m) (repunit3 (m + 1)), f m := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_Ico] at hv
      rw [levelOf''_eq_of_bounds (by omega) hv.1 hv.2]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hcard : repunit3 (m + 1) - repunit3 m = 3 ^ m := by
      have := repunit3_succ_eq'' m; omega
    rw [hcard]

/-- Total excess of the overlapping-range coloring equals `exactUpperSum h` for every `h ≥ 2`. -/
private lemma overlap_excess_sum (h : ℕ) (hh : 2 ≤ h) :
    (∑ v : Fin (nVerts h), (overlapLen h v - (ternaryTreeApex h).degree v)) = exactUpperSum h := by
  let excess : ℕ → ℕ := fun v =>
    if hv : v < nVerts h then
      overlapLen h ⟨v, hv⟩ - (ternaryTreeApex h).degree ⟨v, hv⟩
    else 0
  have hreidx :
      (∑ v : Fin (nVerts h), (overlapLen h v - (ternaryTreeApex h).degree v)) =
      ∑ v ∈ Finset.range (nVerts h), excess v := by
    refine Finset.sum_bij (fun (v : Fin (nVerts h)) _ => v.1) ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_range.2 v.2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
    · intro v _; simp [excess, v.2]
  rw [hreidx]
  have h1_le_nv : 1 ≤ nVerts h := by simp [nVerts]
  have h0lt : 0 < nVerts h := by simp [nVerts]
  have h0a : (0 : ℕ) ≠ nTree h := by
    have := repunit3_mono'' (show 1 ≤ h + 1 by omega)
    simp only [nTree, repunit3] at this ⊢; omega
  have h0l : ¬ nInternal h ≤ 0 := by
    have := repunit3_mono'' (show 1 ≤ h by omega)
    simp only [nInternal, repunit3] at this ⊢; omega
  have h0j : levelOf'' h 0 = 0 := levelOf''_zero h
  by_cases hh2 : h = 2
  · -- Base case `h = 2`: root has excess `1`, all other vertices have excess `0`
    subst hh2
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive excess (Nat.zero_le 1) h1_le_nv]
    have hroot : ∑ v ∈ Finset.Ico 0 1, excess v = 1 := by
      have hI : Finset.Ico 0 1 = {0} := by decide
      rw [hI, Finset.sum_singleton]
      simp only [excess, h0lt, ↓reduceDIte]
      have hln0 : overlapLen 2 ⟨0, h0lt⟩ = 4 := by
        simp [overlapLen, h0a, h0l, h0j]
      rw [hln0, degree_root'' 2 (by omega)]
    have htail : ∑ v ∈ Finset.Ico 1 (nVerts 2), excess v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [Finset.mem_Ico] at hv
      have hv_lt : v < nVerts 2 := hv.2
      simp only [excess, hv_lt, ↓reduceDIte]
      by_cases hva : v = nTree 2
      · have hveq : (⟨v, hv_lt⟩ : Fin (nVerts 2)) = ⟨nTree 2, by simp [nVerts]⟩ := Fin.ext hva
        rw [hveq, degree_apex'' 2]; simp [overlapLen]
      · by_cases hvl : nInternal 2 ≤ v
        · have hv_nt : v < nTree 2 := by simp only [nVerts] at hv_lt; omega
          rw [degree_leaf'' 2 (by omega) ⟨v, hv_lt⟩ hvl hv_nt]
          simp [overlapLen, hva, hvl]
        · have hv_int : v < nInternal 2 := by omega
          rw [degree_internal'' 2 ⟨v, hv_lt⟩ hv.1 hv_int]
          have hkle : 2 - levelOf'' 2 v ≤ 2 := by omega
          simp [overlapLen, hva, hvl, hkle]
    rw [hroot, htail, add_zero]
    simp [exactUpperSum]
  · -- General case `h ≥ 3`: split `range (nVerts h)` at `repunit3 (h - 2)`
    have hh3 : 3 ≤ h := by omega
    have h1_le_rm : 1 ≤ repunit3 (h - 2) := by
      have := repunit3_mono'' (show 1 ≤ h - 2 by omega)
      simpa [repunit3] using this
    have hrm_le_nv : repunit3 (h - 2) ≤ nVerts h := by
      have h1 : repunit3 (h - 2) ≤ nInternal h := repunit3_mono'' (by omega)
      have h2 : nInternal h ≤ nTree h := repunit3_mono'' (Nat.le_succ h)
      simp only [nVerts]; omega
    rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive excess (Nat.zero_le (repunit3 (h - 2))) hrm_le_nv,
        ← Finset.sum_Ico_consecutive excess (Nat.zero_le 1) h1_le_rm]
    have hroot : ∑ v ∈ Finset.Ico 0 1, excess v = 1 + (2 * rad h - 3) := by
      have hI : Finset.Ico 0 1 = {0} := by decide
      rw [hI, Finset.sum_singleton]
      simp only [excess, h0lt, ↓reduceDIte]
      have hln0 : overlapLen h ⟨0, h0lt⟩ = 2 * rad h + 1 := by
        simp [overlapLen, h0a, h0l, h0j, show ¬ h ≤ 2 by omega]
      rw [hln0, degree_root'' h (by omega)]
      have hrad_ge : 9 ≤ rad h := (rad_bounds h hh3).1
      omega
    have hmid :
        ∑ v ∈ Finset.Ico 1 (repunit3 (h - 2)), excess v =
        ∑ v ∈ Finset.Ico 1 (repunit3 (h - 2)), (2 * rad (h - levelOf'' h v) - 3) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_Ico] at hv
      have hv_int : v < nInternal h := lt_of_lt_of_le hv.2 (repunit3_mono'' (by omega))
      have hv_lt : v < nVerts h := lt_of_lt_of_le hv.2 hrm_le_nv
      have hva : v ≠ nTree h := by
        have h2 : nInternal h ≤ nTree h := repunit3_mono'' (Nat.le_succ h)
        omega
      have hvl : ¬ nInternal h ≤ v := by omega
      have hj_lt : levelOf'' h v < h - 2 := by
        have hb := levelOf''_bounds h v (lt_trans hv_int (repunit3_strictMono'' (Nat.lt_succ_self h)))
        by_contra hge
        have : repunit3 (h - 2) ≤ repunit3 (levelOf'' h v) := repunit3_mono'' (by omega)
        omega
      simp only [excess, hv_lt, ↓reduceDIte]
      have hln : overlapLen h ⟨v, hv_lt⟩ = 2 * rad (h - levelOf'' h v) + 1 := by
        simp [overlapLen, hva, hvl, show ¬ h - levelOf'' h v ≤ 2 by omega]
      rw [hln, degree_internal'' h ⟨v, hv_lt⟩ hv.1 hv_int]
      omega
    have htail : ∑ v ∈ Finset.Ico (repunit3 (h - 2)) (nVerts h), excess v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [Finset.mem_Ico] at hv
      have hv_lt : v < nVerts h := hv.2
      simp only [excess, hv_lt, ↓reduceDIte]
      by_cases hva : v = nTree h
      · have hveq : (⟨v, hv_lt⟩ : Fin (nVerts h)) = ⟨nTree h, by simp [nVerts]⟩ := Fin.ext hva
        rw [hveq, degree_apex'' h]; simp [overlapLen]
      · by_cases hvl : nInternal h ≤ v
        · have hv_nt : v < nTree h := by simp only [nVerts] at hv_lt; omega
          rw [degree_leaf'' h (by omega) ⟨v, hv_lt⟩ hvl hv_nt]
          simp [overlapLen, hva, hvl]
        · have hv_int : v < nInternal h := by omega
          have hv1 : 1 ≤ v := le_trans h1_le_rm hv.1
          have hj_ge : h - 2 ≤ levelOf'' h v := by
            have hb := levelOf''_bounds h v (lt_trans hv_int (repunit3_strictMono'' (Nat.lt_succ_self h)))
            by_contra hlt
            have : repunit3 (levelOf'' h v + 1) ≤ repunit3 (h - 2) := repunit3_mono'' (by omega)
            omega
          rw [degree_internal'' h ⟨v, hv_lt⟩ hv1 hv_int]
          simp [overlapLen, hva, hvl, show h - levelOf'' h v ≤ 2 by omega]
    rw [hroot, hmid, htail, add_zero]
    -- Recombine `{0}` and `Ico 1 (repunit3 (h - 2))` into `range (repunit3 (h - 2))`
    have hrecomb :
        (2 * rad h - 3) + ∑ v ∈ Finset.Ico 1 (repunit3 (h - 2)), (2 * rad (h - levelOf'' h v) - 3) =
        ∑ v ∈ Finset.range (repunit3 (h - 2)), (2 * rad (h - levelOf'' h v) - 3) := by
      rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (fun v => 2 * rad (h - levelOf'' h v) - 3)
            (Nat.zero_le 1) h1_le_rm]
      have hI : Finset.Ico 0 1 = {0} := by decide
      rw [hI, Finset.sum_singleton, h0j, Nat.sub_zero]
    rw [add_assoc, hrecomb, sum_range_repunit3_by_level h (h - 2) (by omega) (fun j => 2 * rad (h - j) - 3)]
    rfl

/- ## Section 6: Public theorems — exact upper bound, sandwich, and asymptotic limit `1/2` -/

/-- Exact leading-term upper bound for `G_h = ternaryTreeApex h` (`h ≥ 2`):
there exists `d : ℕ` with `CyclicDeficiencyLe (ternaryTreeApex h) d` and
`72 * d ≤ (36 * h - 73) * 3^h + 144 - 63 * (-1)^h` (in fact achieved with equality by `exactUpperSum h`). -/
theorem cyclic_deficiency_ternaryTreeApex_exact_upper (h : ℕ) (hh : 2 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧
      (72 : ℤ) * (d : ℤ) ≤ (36 * (h : ℤ) - 73) * (3 : ℤ) ^ h + 144 - 63 * (-1 : ℤ) ^ h := by
  refine ⟨exactUpperSum h, ?_, le_of_eq (exactUpperSum_closed h hh)⟩
  exact ⟨3 ^ h, Nat.one_le_pow h 3 (by omega), overlapColor h, overlapColor_proper h hh,
    overlapStart h, overlapLen h, overlapLen_le h hh, overlap_arc_cover h hh,
    le_of_eq (overlap_excess_sum h hh)⟩

/-- Subtraction-free `ℕ` form of `cyclic_deficiency_ternaryTreeApex_exact_upper` (`h ≥ 2`):
some `d` satisfies `CyclicDeficiencyLe (ternaryTreeApex h) d` and
`72 * d + 73 * 3^h ≤ 36 * h * 3^h + (if h % 2 = 0 then 81 else 207)`. -/
theorem cyclic_deficiency_ternaryTreeApex_exact_upper_nat (h : ℕ) (hh : 2 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧
      72 * d + 73 * 3 ^ h ≤ 36 * h * 3 ^ h + (if h % 2 = 0 then 81 else 207) := by
  obtain ⟨d, hd, hle⟩ := cyclic_deficiency_ternaryTreeApex_exact_upper h hh
  refine ⟨d, hd, ?_⟩
  by_cases hev : h % 2 = 0
  · have hsign : (-1 : ℤ) ^ h = 1 := by
      have ⟨m, hm⟩ : Even h := Nat.even_iff.mpr hev
      rw [hm, ← two_mul, pow_mul]; norm_num
    rw [hsign] at hle
    simp only [hev, ↓reduceIte]
    zify; linarith
  · have hsign : (-1 : ℤ) ^ h = -1 := by
      have ⟨m, hm⟩ : Odd h := Nat.odd_iff.mpr (by omega)
      rw [hm, pow_add, pow_mul]; norm_num
    rw [hsign] at hle
    simp only [hev, ↓reduceIte]
    zify; linarith

/-- Clean linear-coefficient upper bound `2 * def_c(G_h) ≤ h * 3^h` for every `h ≥ 1`
(zero `+ O(3^h)` error term, tightening `3 * d ≤ 2 * h * 3^h` to the exact `1/2` leading constant). -/
theorem cyclic_deficiency_ternaryTreeApex_exact_linear (h : ℕ) (hh : 1 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧ 2 * d ≤ h * 3 ^ h := by
  by_cases h1 : h = 1
  · subst h1
    exact ⟨0, cyclic_deficiency_ternaryTreeApex_one, by decide⟩
  · obtain ⟨d, hd, hle⟩ := cyclic_deficiency_ternaryTreeApex_exact_upper_nat h (by omega)
    have h9 : 9 ≤ 3 ^ h := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    have htail : (if h % 2 = 0 then 81 else 207) ≤ 73 * 3 ^ h := by
      split_ifs <;> omega
    have hmul : 36 * (2 * d) = 72 * d := by ring
    have hmul2 : 36 * (h * 3 ^ h) = 36 * h * 3 ^ h := by ring
    exact ⟨d, hd, by omega⟩

/-- The overlapping-range upper bound lies below `|V(G_h)|` for every `1 ≤ h ≤ 5`
(`U_1 = 0 ≤ 5`, `U_2 = 1 ≤ 14`, `U_3 = 16 ≤ 41`, `U_4 = 81 ≤ 122`, `U_5 = 364 ≤ 365`). -/
theorem cyclic_deficiency_ternaryTreeApex_le_nVerts_of_le_five (h : ℕ) (hh1 : 1 ≤ h) (hh5 : h ≤ 5) :
    CyclicDeficiencyLe (ternaryTreeApex h) (nVerts h) := by
  have hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ →
      CyclicDeficiencyLe (ternaryTreeApex h) d₁ → CyclicDeficiencyLe (ternaryTreeApex h) d₂ := by
    rintro d₁ d₂ hle ⟨t, ht, α, hα, st, ln, hln, hcov, hsum⟩
    exact ⟨t, ht, α, hα, st, ln, hln, hcov, hsum.trans hle⟩
  by_cases h1 : h = 1
  · subst h1; exact hmono (Nat.zero_le _) cyclic_deficiency_ternaryTreeApex_one
  · obtain ⟨d, hd, hle⟩ := cyclic_deficiency_ternaryTreeApex_exact_upper_nat h (by omega)
    have hd_le : d ≤ nVerts h := by
      have hh_cases : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
      rcases hh_cases with rfl | rfl | rfl | rfl <;>
        simp only [nVerts, nTree, repunit3] at hle ⊢ <;> norm_num at hle ⊢ <;> omega
    exact hmono hd_le hd

private lemma cyclicDeficiency_nonempty_ternaryTreeApex (h : ℕ) (hh : 1 ≤ h) :
    {d : ℕ | CyclicDeficiencyLe (ternaryTreeApex h) d}.Nonempty := by
  obtain ⟨d, hd, _⟩ := cyclic_deficiency_ternaryTreeApex_exact_linear h hh
  exact ⟨d, hd⟩

/-- Exact two-sided sandwich on `def_c(G_h) = cyclicDeficiency (ternaryTreeApex h)` for every `h ≥ 2`:
`36 * (h - 5) * 3^h + 180 ≤ 72 * def_c(G_h) ≤ (36 * h - 73) * 3^h + 144 - 63 * (-1)^h`. -/
theorem cyclic_deficiency_ternaryTreeApex_sandwich (h : ℕ) (hh : 2 ≤ h) :
    (36 * ((h : ℤ) - 5)) * (3 : ℤ) ^ h + 180 ≤
      (72 : ℤ) * (cyclicDeficiency (ternaryTreeApex h) : ℤ) ∧
    (72 : ℤ) * (cyclicDeficiency (ternaryTreeApex h) : ℤ) ≤
      (36 * (h : ℤ) - 73) * (3 : ℤ) ^ h + 144 - 63 * (-1 : ℤ) ^ h := by
  have hmem : CyclicDeficiencyLe (ternaryTreeApex h) (cyclicDeficiency (ternaryTreeApex h)) :=
    Nat.sInf_mem (cyclicDeficiency_nonempty_ternaryTreeApex h (by omega))
  have hlb_nat := cyclic_deficiency_ternaryTreeApex_ge h (by omega) _ hmem
  have hlb : (36 * ((h : ℤ) - 5)) * (3 : ℤ) ^ h + 180 ≤
      (72 : ℤ) * (cyclicDeficiency (ternaryTreeApex h) : ℤ) := by
    have hlb_z : (h : ℤ) * (3 : ℤ) ^ h + 5 ≤
        2 * (cyclicDeficiency (ternaryTreeApex h) : ℤ) + 5 * (3 : ℤ) ^ h := by
      exact_mod_cast hlb_nat
    linarith
  obtain ⟨d, hd, hub⟩ := cyclic_deficiency_ternaryTreeApex_exact_upper h hh
  have hle_d : cyclicDeficiency (ternaryTreeApex h) ≤ d := Nat.sInf_le hd
  have hle_z : (cyclicDeficiency (ternaryTreeApex h) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hle_d
  exact ⟨hlb, by linarith⟩

/-- Exact asymptotic limit `lim_{h → ∞} def_c(G_h) / (h · 3^h) = 1/2`. -/
theorem cyclic_deficiency_ternaryTreeApex_tendsto :
    Filter.Tendsto
      (fun h : ℕ => (cyclicDeficiency (ternaryTreeApex h) : ℝ) / ((h : ℝ) * (3 : ℝ) ^ h))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hg : Filter.Tendsto (fun h : ℕ => (1 / 2 : ℝ) - (5 / 2 : ℝ) / (h : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    simpa [sub_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (5 / 2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hu : Filter.Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) :=
    tendsto_const_nhds
  have hle_l : ∀ᶠ h : ℕ in Filter.atTop,
      (1 / 2 : ℝ) - (5 / 2 : ℝ) / (h : ℝ) ≤
        (cyclicDeficiency (ternaryTreeApex h) : ℝ) / ((h : ℝ) * (3 : ℝ) ^ h) := by
    refine Filter.eventually_atTop.mpr ⟨2, fun h hh => ?_⟩
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ h := by positivity
    have hden_pos : (0 : ℝ) < (h : ℝ) * (3 : ℝ) ^ h := mul_pos hh_pos h3_pos
    have hmem : CyclicDeficiencyLe (ternaryTreeApex h) (cyclicDeficiency (ternaryTreeApex h)) :=
      Nat.sInf_mem (cyclicDeficiency_nonempty_ternaryTreeApex h (by omega))
    have hlb_nat := cyclic_deficiency_ternaryTreeApex_ge h (by omega) _ hmem
    have hlb_r : (h : ℝ) * (3 : ℝ) ^ h + 5 ≤
        2 * (cyclicDeficiency (ternaryTreeApex h) : ℝ) + 5 * (3 : ℝ) ^ h := by
      exact_mod_cast hlb_nat
    rw [le_div_iff₀ hden_pos]
    have hfield : ((1 / 2 : ℝ) - (5 / 2 : ℝ) / (h : ℝ)) * ((h : ℝ) * (3 : ℝ) ^ h) =
        ((h : ℝ) * (3 : ℝ) ^ h - 5 * (3 : ℝ) ^ h) / 2 := by
      field_simp [ne_of_gt hh_pos]
    rw [hfield]
    linarith
  have hle_u : ∀ᶠ h : ℕ in Filter.atTop,
      (cyclicDeficiency (ternaryTreeApex h) : ℝ) / ((h : ℝ) * (3 : ℝ) ^ h) ≤ (1 / 2 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨2, fun h hh => ?_⟩
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ h := by positivity
    have hden_pos : (0 : ℝ) < (h : ℝ) * (3 : ℝ) ^ h := mul_pos hh_pos h3_pos
    obtain ⟨d, hd, hlin⟩ := cyclic_deficiency_ternaryTreeApex_exact_linear h (by omega)
    have hle_d : cyclicDeficiency (ternaryTreeApex h) ≤ d := Nat.sInf_le hd
    have hub_nat : 2 * cyclicDeficiency (ternaryTreeApex h) ≤ h * 3 ^ h := by omega
    have hub_r : 2 * (cyclicDeficiency (ternaryTreeApex h) : ℝ) ≤ (h : ℝ) * (3 : ℝ) ^ h := by
      exact_mod_cast hub_nat
    rw [div_le_iff₀ hden_pos]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hu hle_l hle_u

end CyclicDeficiency
