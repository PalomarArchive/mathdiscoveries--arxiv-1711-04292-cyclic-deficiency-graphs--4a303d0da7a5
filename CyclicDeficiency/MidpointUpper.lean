module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CyclicDeficiency.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tight midpoint-shift upper bound for `G_h = ternaryTreeApex h`

Constructs an explicit proper `3^h`-edge coloring of `G_h` for every `h ≥ 1`:
- the apex edge to leaf `l ∈ [0, 3^h)` gets color `l (mod 3^h)`;
- the tree edge entering a non-root vertex `w` at depth `j ≥ 1` gets color
  `blockMid h w + (-1)^j (mod 3^h)`, where `blockMid h w` is the midpoint of `w`'s
  consecutive leaf block of odd size `3^(h - j)`.

Proves:
- `cyclic_deficiency_ternaryTreeApex_one`: `CyclicDeficiencyLe (ternaryTreeApex 1) 0`.
- `cyclic_deficiency_ternaryTreeApex_le`: for `h ≥ 2`, there exists `d` with
  `CyclicDeficiencyLe (ternaryTreeApex h) d` and `6 * d + 7 * 3 ^ h ≤ 4 * h * 3 ^ h + 15`
  (equivalently `2 * d ≤ (4 * h - 7) * 3 ^ (h - 1) + 5`).
- `cyclic_deficiency_ternaryTreeApex_le_linear`: for `h ≥ 1`, there exists `d` with
  `CyclicDeficiencyLe (ternaryTreeApex h) d` and `3 * d ≤ 2 * h * 3 ^ h`.
-/

@[expose] public section

namespace CyclicDeficiency

/- ## Section 1: Repunit, level, and leaf-block midpoint identities -/

private lemma repunit3_formula' (h : ℕ) : 2 * repunit3 h + 1 = 3 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [repunit3, pow_succ]; omega

private lemma repunit3_mono' {a b : ℕ} (hab : a ≤ b) : repunit3 a ≤ repunit3 b := by
  have h1 := repunit3_formula' a
  have h2 := repunit3_formula' b
  have hpow : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hab
  omega

private lemma repunit3_strictMono' {a b : ℕ} (hab : a < b) : repunit3 a < repunit3 b := by
  have h1 := repunit3_formula' a
  have h2 := repunit3_formula' b
  have hpow : 3 ^ a < 3 ^ b := Nat.pow_lt_pow_right (by omega) hab
  omega

private lemma repunit3_succ_eq (k : ℕ) : repunit3 (k + 1) = 3 ^ k + repunit3 k := by
  have h1 := repunit3_formula' k
  have h2 := repunit3_formula' (k + 1)
  rw [pow_succ] at h2
  omega

private lemma nTree_sub_nInternal' (h : ℕ) : nTree h - nInternal h = 3 ^ h := by
  simp only [nTree, nInternal, repunit3_succ_eq, Nat.add_sub_cancel]

private def levelOf' : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, v => if v < repunit3 (d + 1) then levelOf' d v else d + 1

private lemma levelOf'_le (d v : ℕ) : levelOf' d v ≤ d := by
  induction d with
  | zero => simp [levelOf']
  | succ d ih =>
    simp only [levelOf']
    split_ifs
    · exact Nat.le_succ_of_le ih
    · exact le_rfl

private lemma levelOf'_bounds (d v : ℕ) (hv : v < repunit3 (d + 1)) :
    repunit3 (levelOf' d v) ≤ v ∧ v < repunit3 (levelOf' d v + 1) := by
  induction d with
  | zero => simp only [levelOf', repunit3] at hv ⊢; omega
  | succ d ih =>
    simp only [levelOf']
    split_ifs with hlt
    · exact ih hlt
    · exact ⟨by omega, hv⟩

private lemma levelOf'_eq_of_bounds {h d v : ℕ} (hd : d ≤ h)
    (h1 : repunit3 d ≤ v) (h2 : v < repunit3 (d + 1)) : levelOf' h v = d := by
  have hv : v < repunit3 (h + 1) := lt_of_lt_of_le h2 (repunit3_mono' (Nat.succ_le_succ hd))
  have hb := levelOf'_bounds h v hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : repunit3 (levelOf' h v + 1) ≤ repunit3 d := repunit3_mono' (by omega)
    omega
  · have : repunit3 (d + 1) ≤ repunit3 (levelOf' h v) := repunit3_mono' (by omega)
    omega

private lemma levelOf'_zero (h : ℕ) : levelOf' h 0 = 0 :=
  levelOf'_eq_of_bounds (Nat.zero_le h) (by simp [repunit3]) (by simp [repunit3])

private lemma levelOf'_pos_of_pos (h v : ℕ) (hv1 : 1 ≤ v) (hv2 : v < nTree h) :
    1 ≤ levelOf' h v := by
  have hb := levelOf'_bounds h v hv2
  by_contra h0
  have heq : levelOf' h v = 0 := by omega
  rw [heq] at hb
  simp [repunit3] at hb
  omega

private lemma levelOf'_leaf (h v : ℕ) (h1 : nInternal h ≤ v) (h2 : v < nTree h) :
    levelOf' h v = h :=
  levelOf'_eq_of_bounds le_rfl h1 h2

private lemma levelOf'_internal_lt (h v : ℕ) (hv : v < nInternal h) :
    levelOf' h v < h := by
  have hb := levelOf'_bounds h v (lt_trans hv (repunit3_strictMono' (Nat.lt_succ_self h)))
  by_contra hge
  have heq : levelOf' h v = h := by have := levelOf'_le h v; omega
  rw [heq] at hb
  simp only [nInternal] at hv
  omega

private lemma levelOf'_child (h v r : ℕ) (hv : v < nInternal h) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    levelOf' h (3 * v + r) = levelOf' h v + 1 := by
  have hlt : levelOf' h v < h := levelOf'_internal_lt h v hv
  have hb := levelOf'_bounds h v (lt_trans hv (repunit3_strictMono' (Nat.lt_succ_self h)))
  refine levelOf'_eq_of_bounds (Nat.succ_le_of_lt hlt) ?_ ?_
  · rw [show repunit3 (levelOf' h v + 1) = 3 * repunit3 (levelOf' h v) + 1 from rfl]; omega
  · rw [show repunit3 (levelOf' h v + 1 + 1) = 3 * repunit3 (levelOf' h v + 1) + 1 from rfl]; omega

/-- Exact midpoint of the consecutive leaf block below tree vertex `v` in `T_{3,h}`. -/
private def blockMid (h v : ℕ) : ℕ :=
  (v - repunit3 (levelOf' h v)) * 3 ^ (h - levelOf' h v) + repunit3 (h - levelOf' h v)

private lemma blockMid_ge (h v : ℕ) (hv : v < nInternal h) :
    3 ^ (h - levelOf' h v - 1) ≤ blockMid h v := by
  have hlt := levelOf'_internal_lt h v hv
  unfold blockMid
  set k := h - levelOf' h v - 1
  have hstep : h - levelOf' h v = k + 1 := by omega
  rw [hstep, repunit3_succ_eq]
  omega

private lemma blockMid_leaf (h w : ℕ) (h1 : nInternal h ≤ w) (h2 : w < nTree h) :
    blockMid h w = w - nInternal h := by
  unfold blockMid
  rw [levelOf'_leaf h w h1 h2, Nat.sub_self, pow_zero, mul_one, repunit3, add_zero]
  rfl

private lemma blockMid_child_one (h v : ℕ) (hv : v < nInternal h) :
    blockMid h (3 * v + 1) + 3 ^ (h - levelOf' h v - 1) = blockMid h v := by
  have hlt := levelOf'_internal_lt h v hv
  have hb := levelOf'_bounds h v (lt_trans hv (repunit3_strictMono' (Nat.lt_succ_self h)))
  set j := levelOf' h v
  set k := h - j - 1
  have hkj : h - j = k + 1 := by omega
  have hkj1 : h - (j + 1) = k := by omega
  have hpos : 3 * v + 1 - repunit3 (j + 1) = 3 * (v - repunit3 j) := by
    rw [show repunit3 (j + 1) = 3 * repunit3 j + 1 from rfl]; omega
  unfold blockMid
  rw [levelOf'_child h v 1 hv le_rfl (by omega)]
  change (3 * v + 1 - repunit3 (j + 1)) * 3 ^ (h - (j + 1)) + repunit3 (h - (j + 1)) + 3 ^ k =
    (v - repunit3 j) * 3 ^ (h - j) + repunit3 (h - j)
  rw [hpos, hkj1, hkj, pow_succ, repunit3_succ_eq]
  ring

private lemma blockMid_child_two (h v : ℕ) (hv : v < nInternal h) :
    blockMid h (3 * v + 2) = blockMid h v := by
  have hlt := levelOf'_internal_lt h v hv
  have hb := levelOf'_bounds h v (lt_trans hv (repunit3_strictMono' (Nat.lt_succ_self h)))
  set j := levelOf' h v
  set k := h - j - 1
  have hkj : h - j = k + 1 := by omega
  have hkj1 : h - (j + 1) = k := by omega
  have hpos : 3 * v + 2 - repunit3 (j + 1) = 3 * (v - repunit3 j) + 1 := by
    rw [show repunit3 (j + 1) = 3 * repunit3 j + 1 from rfl]; omega
  unfold blockMid
  rw [levelOf'_child h v 2 hv (by omega) (by omega)]
  change (3 * v + 2 - repunit3 (j + 1)) * 3 ^ (h - (j + 1)) + repunit3 (h - (j + 1)) =
    (v - repunit3 j) * 3 ^ (h - j) + repunit3 (h - j)
  rw [hpos, hkj1, hkj, pow_succ, repunit3_succ_eq]
  ring

private lemma blockMid_child_three (h v : ℕ) (hv : v < nInternal h) :
    blockMid h (3 * v + 3) = blockMid h v + 3 ^ (h - levelOf' h v - 1) := by
  have hlt := levelOf'_internal_lt h v hv
  have hb := levelOf'_bounds h v (lt_trans hv (repunit3_strictMono' (Nat.lt_succ_self h)))
  set j := levelOf' h v
  set k := h - j - 1
  have hkj : h - j = k + 1 := by omega
  have hkj1 : h - (j + 1) = k := by omega
  have hpos : 3 * v + 3 - repunit3 (j + 1) = 3 * (v - repunit3 j) + 2 := by
    rw [show repunit3 (j + 1) = 3 * repunit3 j + 1 from rfl]; omega
  unfold blockMid
  rw [levelOf'_child h v 3 hv (by omega) le_rfl]
  change (3 * v + 3 - repunit3 (j + 1)) * 3 ^ (h - (j + 1)) + repunit3 (h - (j + 1)) =
    (v - repunit3 j) * 3 ^ (h - j) + repunit3 (h - j) + 3 ^ k
  rw [hpos, hkj1, hkj, pow_succ, repunit3_succ_eq]
  ring

/- ## Section 2: Graph adjacency and exact vertex degrees of `ternaryTreeApex h` -/

private lemma ternaryTreeApex_adj' (h : ℕ) (u v : Fin (nVerts h)) :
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

private lemma degree_root' (h : ℕ) (hh : 1 ≤ h) :
    (ternaryTreeApex h).degree ⟨0, by simp [nVerts]⟩ = 3 := by
  have hni : 1 ≤ nInternal h := by
    have := repunit3_mono' hh; simpa [nInternal, repunit3] using this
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
    rw [ternaryTreeApex_adj']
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

private lemma degree_internal' (h : ℕ) (u : Fin (nVerts h)) (hu1 : 1 ≤ u.1) (hu2 : u.1 < nInternal h) :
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
    rw [ternaryTreeApex_adj']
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

private lemma degree_leaf' (h : ℕ) (hh : 1 ≤ h) (u : Fin (nVerts h))
    (hu1 : nInternal h ≤ u.1) (hu2 : u.1 < nTree h) :
    (ternaryTreeApex h).degree u = 2 := by
  have hni : 1 ≤ nInternal h := by
    have := repunit3_mono' hh; simpa [nInternal, repunit3] using this
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  let vp : Fin (nVerts h) := ⟨(u.1 - 1) / 3, by simp [nVerts]; omega⟩
  let va : Fin (nVerts h) := ⟨nTree h, by simp [nVerts]⟩
  have hnf : (ternaryTreeApex h).neighborFinset u = {vp, va} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, vp, va]
    rw [ternaryTreeApex_adj']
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

private lemma degree_apex' (h : ℕ) :
    (ternaryTreeApex h).degree ⟨nTree h, by simp [nVerts]⟩ = 3 ^ h := by
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  let va : Fin (nVerts h) := ⟨nTree h, by simp [nVerts]⟩
  have hnf : (ternaryTreeApex h).neighborFinset va =
      Finset.univ.filter (fun w : Fin (nVerts h) => nInternal h ≤ w.1 ∧ w.1 < nTree h) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, va]
    rw [ternaryTreeApex_adj']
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
  rw [hcard, Nat.card_Ico, nTree_sub_nInternal']

/- ## Section 3: Exact base case `h = 1` -/

/-- Exact base case `h = 1`: `def_c(G_1) = 0`, witnessed by `CyclicDeficiencyLe (ternaryTreeApex 1) 0`. -/
theorem cyclic_deficiency_ternaryTreeApex_one :
    CyclicDeficiencyLe (ternaryTreeApex 1) 0 := by
  let α : Sym2 (Fin (nVerts 1)) → Fin 3 :=
    Sym2.lift ⟨fun a b =>
      let lo := if a.1 ≤ b.1 then a.1 else b.1
      let hi := if a.1 ≤ b.1 then b.1 else a.1
      if hi = 4 then ⟨lo % 3, Nat.mod_lt _ (by decide)⟩
      else ⟨(hi - 1) % 3, Nat.mod_lt _ (by decide)⟩,
      by
        intro a b
        dsimp only
        by_cases h1 : a.1 ≤ b.1 <;> by_cases h2 : b.1 ≤ a.1
        · have heq : a.1 = b.1 := by omega
          simp [heq]
        · simp [h1, h2]
        · simp [h1, h2]
        · omega⟩
  let st : Fin (nVerts 1) → ℕ := fun v =>
    match v.1 with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | _ => 0
  let ln : Fin (nVerts 1) → ℕ := fun v =>
    match v.1 with
    | 0 => 3
    | 1 => 2
    | 2 => 2
    | 3 => 2
    | _ => 3
  refine ⟨3, by decide, α, ?_, st, ln, ?_, ?_, ?_⟩
  · intro u v w huv huw hvw
    rw [ternaryTreeApex_adj'] at huv huw
    fin_cases u <;> fin_cases v <;> fin_cases w
    all_goals simp_all [α, nVerts, nTree, nInternal, repunit3]
    all_goals decide
  · intro v
    fin_cases v <;> decide
  · intro v u hvu
    rw [ternaryTreeApex_adj'] at hvu
    fin_cases v <;> fin_cases u <;>
      simp only [nTree, nInternal, repunit3] at hvu
    all_goals
      try (exfalso; revert hvu; decide)
    all_goals first
      | exact ⟨0, by dsimp [ln]; decide, by dsimp [α, st]; decide⟩
      | exact ⟨1, by dsimp [ln]; decide, by dsimp [α, st]; decide⟩
      | exact ⟨2, by dsimp [ln]; decide, by dsimp [α, st]; decide⟩
  · refine Nat.le_of_eq (Finset.sum_eq_zero fun v _ => ?_)
    fin_cases v
    · show ln ⟨0, by simp [nVerts]⟩ - (ternaryTreeApex 1).degree ⟨0, by simp [nVerts]⟩ = 0
      rw [degree_root' 1 le_rfl]; rfl
    · show ln ⟨1, by decide⟩ - (ternaryTreeApex 1).degree ⟨1, by decide⟩ = 0
      rw [degree_leaf' 1 le_rfl ⟨1, by decide⟩ (by decide) (by decide)]; rfl
    · show ln ⟨2, by decide⟩ - (ternaryTreeApex 1).degree ⟨2, by decide⟩ = 0
      rw [degree_leaf' 1 le_rfl ⟨2, by decide⟩ (by decide) (by decide)]; rfl
    · show ln ⟨3, by decide⟩ - (ternaryTreeApex 1).degree ⟨3, by decide⟩ = 0
      rw [degree_leaf' 1 le_rfl ⟨3, by decide⟩ (by decide) (by decide)]; rfl
    · show ln ⟨nTree 1, by simp [nVerts]⟩ - (ternaryTreeApex 1).degree ⟨nTree 1, by simp [nVerts]⟩ = 0
      rw [degree_apex' 1]; rfl

/- ## Section 4: Midpoint-shift coloring for `h ≥ 2` -/

/-- Shift `(-1)^j mod 3^h`: `1` for even depth `j`, `3^h - 1` for odd depth `j`. -/
private def levelShift (h j : ℕ) : ℕ :=
  if j % 2 = 0 then 1 else 3 ^ h - 1

/-- Midpoint-shift edge coloring of `G_h = ternaryTreeApex h` using `3^h` colors. -/
private def midpointColor (h : ℕ) : Sym2 (Fin (nVerts h)) → Fin (3 ^ h) :=
  Sym2.lift ⟨fun a b =>
    let lo := min a.1 b.1
    let hi := max a.1 b.1
    if hi = nTree h then
      ⟨(lo - nInternal h) % 3 ^ h, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
    else
      ⟨(blockMid h hi + levelShift h (levelOf' h hi)) % 3 ^ h,
        Nat.mod_lt _ (Nat.pow_pos (by omega))⟩,
    by intro a b; simp [min_comm, max_comm]⟩

private lemma mod_ne_of_add_eq {D a b δ : ℕ} (hδ0 : 0 < δ) (hδD : δ < D)
    (heq : (a + δ) % D = b % D) : a % D ≠ b % D := by
  intro h
  rw [← h] at heq
  set r := a % D
  have hr : r < D := Nat.mod_lt _ (by omega)
  have h1 : (a + δ) % D = (r + δ) % D := by
    rw [Nat.add_mod a δ D, Nat.add_mod r δ D]
    dsimp only [r]
    rw [Nat.mod_mod]
  rw [h1] at heq
  by_cases hlt : r + δ < D
  · rw [Nat.mod_eq_of_lt hlt] at heq; omega
  · have hsplit : r + δ = D + (r + δ - D) := by omega
    rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq
    omega

private lemma midpointColor_child (h : ℕ) (u v : Fin (nVerts h))
    (hu : u.1 < nInternal h)
    (hchild : v.1 = 3 * u.1 + 1 ∨ v.1 = 3 * u.1 + 2 ∨ v.1 = 3 * u.1 + 3) :
    (midpointColor h s(u, v)).1 = (blockMid h v.1 + levelShift h (levelOf' h v.1)) % 3 ^ h := by
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  have hlt : u.1 < v.1 := by omega
  have hv_lt : v.1 < nTree h := by omega
  unfold midpointColor
  simp only [Sym2.lift_mk, max_eq_right (le_of_lt hlt), ne_of_lt hv_lt, ↓reduceIte]

private lemma midpointColor_parent (h : ℕ) (u p : Fin (nVerts h))
    (hp : p.1 < nInternal h)
    (hchild : u.1 = 3 * p.1 + 1 ∨ u.1 = 3 * p.1 + 2 ∨ u.1 = 3 * p.1 + 3) :
    (midpointColor h s(u, p)).1 = (blockMid h u.1 + levelShift h (levelOf' h u.1)) % 3 ^ h := by
  rw [Sym2.eq_swap]
  exact midpointColor_child h p u hp hchild

private lemma midpointColor_apex (h : ℕ) (w va : Fin (nVerts h))
    (hw1 : nInternal h ≤ w.1) (hw2 : w.1 < nTree h) (hva : va.1 = nTree h) :
    (midpointColor h s(w, va)).1 = w.1 - nInternal h := by
  have hsub : w.1 - nInternal h < 3 ^ h := by
    have := nTree_sub_nInternal' h; omega
  have h1 : max w.1 va.1 = nTree h := by rw [hva]; exact max_eq_right (le_of_lt hw2)
  have h2 : min w.1 va.1 = w.1 := by rw [hva]; exact min_eq_left (le_of_lt hw2)
  simp [midpointColor, h1, h2, Nat.mod_eq_of_lt hsub]

private lemma midpointColor_proper (h : ℕ) (hh : 2 ≤ h) :
    IsProperEdgeColoring (ternaryTreeApex h) (midpointColor h) := by
  have hD9 : 9 ≤ 3 ^ h := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
  intro u v w huv huw hvw hcol
  have hval : (midpointColor h s(u, v)).1 = (midpointColor h s(u, w)).1 := congrArg Fin.val hcol
  have hne : v.1 ≠ w.1 := fun e => hvw (Fin.ext e)
  rw [ternaryTreeApex_adj'] at huv huw
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  -- Split by vertex class of `u`
  by_cases hua : u.1 = nTree h
  · -- Apex: `v` and `w` are distinct leaves
    have hv : nInternal h ≤ v.1 ∧ v.1 < nTree h := by
      rcases huv with ⟨h1, _⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨_, h1, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have hw : nInternal h ≤ w.1 ∧ w.1 < nTree h := by
      rcases huw with ⟨h1, _⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨_, h1, _⟩ | ⟨h1, h2, _⟩ <;> omega
    rw [Sym2.eq_swap, midpointColor_apex h v u hv.1 hv.2 hua] at hval
    rw [Sym2.eq_swap, midpointColor_apex h w u hw.1 hw.2 hua] at hval
    omega
  · by_cases hul : nInternal h ≤ u.1
    · -- Leaf: one neighbor is apex, the other is parent
      have hu_lt : u.1 < nTree h := by have := u.2; simp only [nVerts] at this; omega
      have hnb : ∀ x : Fin (nVerts h), (ternaryTreeApex h).Adj u x →
          x.1 = nTree h ∨ (x.1 < nInternal h ∧
            (u.1 = 3 * x.1 + 1 ∨ u.1 = 3 * x.1 + 2 ∨ u.1 = 3 * x.1 + 3)) := by
        intro x hx
        rw [ternaryTreeApex_adj'] at hx
        rcases hx with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h4⟩
        · omega
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl h3
        · omega
      have hvb := hnb v ((ternaryTreeApex_adj' h u v).2 huv)
      have hwb := hnb w ((ternaryTreeApex_adj' h u w).2 huw)
      have hleaf_case : ∀ (va vp : Fin (nVerts h)),
          va.1 = nTree h →
          (vp.1 < nInternal h ∧ (u.1 = 3 * vp.1 + 1 ∨ u.1 = 3 * vp.1 + 2 ∨ u.1 = 3 * vp.1 + 3)) →
          (midpointColor h s(u, va)).1 ≠ (midpointColor h s(u, vp)).1 := by
        intro va vp hva ⟨hvp1, hvp2⟩
        rw [midpointColor_apex h u va hul hu_lt hva, midpointColor_parent h u vp hvp1 hvp2,
          blockMid_leaf h u.1 hul hu_lt, levelOf'_leaf h u.1 hul hu_lt]
        have hlt_sub : u.1 - nInternal h < 3 ^ h := by have := nTree_sub_nInternal' h; omega
        conv_lhs => rw [← Nat.mod_eq_of_lt hlt_sub]
        have hsh_pos : 0 < levelShift h h := by unfold levelShift; split_ifs <;> omega
        have hsh_lt : levelShift h h < 3 ^ h := by unfold levelShift; split_ifs <;> omega
        exact mod_ne_of_add_eq hsh_pos hsh_lt rfl
      rcases hvb with hva | hvp <;> rcases hwb with hwa | hwp
      · omega
      · exact hleaf_case v w hva hwp hval
      · exact hleaf_case w v hwa hvp hval.symm
      · rcases hvp with ⟨_, h1 | h1 | h1⟩ <;> rcases hwp with ⟨_, h2 | h2 | h2⟩ <;> omega
    · -- Internal vertex `u.1 < nInternal h`
      have hu_int : u.1 < nInternal h := by omega
      set j := levelOf' h u.1
      have hj_lt : j < h := levelOf'_internal_lt h u.1 hu_int
      set k := h - j - 1
      set M := blockMid h u.1
      have hM_ge : 3 ^ k ≤ M := blockMid_ge h u.1 hu_int
      have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by omega)
      have h3k_mul3 : 3 * 3 ^ k ≤ 3 ^ h := by
        calc 3 * 3 ^ k = 3 ^ (k + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      set s := levelShift h (j + 1)
      -- Helper giving the color of any neighbor `x` of `u`:
      -- `0` = parent, `1` = left child, `2` = mid child, `3` = right child
      have hchild_val : ∀ x : Fin (nVerts h),
          (x.1 = 3 * u.1 + 1 → (midpointColor h s(u, x)).1 = (M - 3 ^ k + s) % 3 ^ h) ∧
          (x.1 = 3 * u.1 + 2 → (midpointColor h s(u, x)).1 = (M + s) % 3 ^ h) ∧
          (x.1 = 3 * u.1 + 3 → (midpointColor h s(u, x)).1 = (M + 3 ^ k + s) % 3 ^ h) := by
        intro x
        refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
        · rw [midpointColor_child h u x hu_int (Or.inl hx), hx,
            levelOf'_child h u.1 1 hu_int le_rfl (by omega)]
          have hbc : blockMid h (3 * u.1 + 1) + 3 ^ k = M := blockMid_child_one h u.1 hu_int
          have heq : blockMid h (3 * u.1 + 1) = M - 3 ^ k := by omega
          change (blockMid h (3 * u.1 + 1) + s) % 3 ^ h = (M - 3 ^ k + s) % 3 ^ h
          rw [heq]
        · rw [midpointColor_child h u x hu_int (Or.inr (Or.inl hx)), hx,
            levelOf'_child h u.1 2 hu_int (by omega) (by omega), blockMid_child_two h u.1 hu_int]
        · rw [midpointColor_child h u x hu_int (Or.inr (Or.inr hx)), hx,
            levelOf'_child h u.1 3 hu_int (by omega) le_rfl, blockMid_child_three h u.1 hu_int]
      -- Pairwise distinctness of the 3 child colors:
      have h12 : (M - 3 ^ k + s) % 3 ^ h ≠ (M + s) % 3 ^ h :=
        mod_ne_of_add_eq h3k_pos (by omega) (by congr 1; omega)
      have h23 : (M + s) % 3 ^ h ≠ (M + 3 ^ k + s) % 3 ^ h :=
        mod_ne_of_add_eq h3k_pos (by omega) (by congr 1; omega)
      have h13 : (M - 3 ^ k + s) % 3 ^ h ≠ (M + 3 ^ k + s) % 3 ^ h :=
        mod_ne_of_add_eq (by omega : 0 < 2 * 3 ^ k) (by omega) (by congr 1; omega)
      -- Distinctness of parent color `(M + levelShift h j) % 3^h` vs all 3 children when `1 ≤ u.1`:
      have hparent_ne : ∀ p : Fin (nVerts h),
          p.1 < nInternal h →
          (u.1 = 3 * p.1 + 1 ∨ u.1 = 3 * p.1 + 2 ∨ u.1 = 3 * p.1 + 3) →
          (midpointColor h s(u, p)).1 ≠ (M - 3 ^ k + s) % 3 ^ h ∧
          (midpointColor h s(u, p)).1 ≠ (M + s) % 3 ^ h ∧
          (midpointColor h s(u, p)).1 ≠ (M + 3 ^ k + s) % 3 ^ h := by
        intro p hp1 hp2
        have hu_pos : 1 ≤ u.1 := by rcases hp2 with h1 | h1 | h1 <;> omega
        have hj_pos : 1 ≤ j := levelOf'_pos_of_pos h u.1 hu_pos (by omega)
        have h9_3k : 9 * 3 ^ k ≤ 3 ^ h := by
          calc 9 * 3 ^ k = 3 ^ (k + 2) := by rw [pow_succ, pow_succ]; ring
            _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        rw [midpointColor_parent h u p hp1 hp2]
        change (M + levelShift h j) % 3 ^ h ≠ _ ∧ _ ∧ _
        by_cases hpar : j % 2 = 0
        · have hj1 : (j + 1) % 2 ≠ 0 := by omega
          have hlj : levelShift h j = 1 := by simp [levelShift, hpar]
          have hls : s = 3 ^ h - 1 := by simp [s, levelShift, hj1]
          rw [hlj, hls]
          refine ⟨?_, ?_, ?_⟩
          · refine (mod_ne_of_add_eq (δ := 3 ^ k + 2) (by omega) (by omega) ?_).symm
            have : M - 3 ^ k + (3 ^ h - 1) + (3 ^ k + 2) = 3 ^ h + (M + 1) := by omega
            rw [this, Nat.add_mod_left]
          · refine (mod_ne_of_add_eq (δ := 2) (by omega) (by omega) ?_).symm
            have : M + (3 ^ h - 1) + 2 = 3 ^ h + (M + 1) := by omega
            rw [this, Nat.add_mod_left]
          · by_cases hk0 : k = 0
            · rw [hk0, pow_zero]
              refine (mod_ne_of_add_eq (δ := 1) (by omega) (by omega) ?_).symm
              have : M + 1 + (3 ^ h - 1) + 1 = 3 ^ h + (M + 1) := by omega
              rw [this, Nat.add_mod_left]
            · have h3k3 : 3 ≤ 3 ^ k := by
                calc 3 = 3 ^ 1 := by norm_num
                  _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              refine mod_ne_of_add_eq (δ := 3 ^ k - 2) (by omega) (by omega) ?_
              have : M + 1 + (3 ^ k - 2) + 3 ^ h = M + 3 ^ k + (3 ^ h - 1) := by omega
              rw [← Nat.add_mod_right (M + 1 + (3 ^ k - 2)) (3 ^ h), this]
        · have hj1 : (j + 1) % 2 = 0 := by omega
          have hlj : levelShift h j = 3 ^ h - 1 := by simp [levelShift, hpar]
          have hls : s = 1 := by simp [s, levelShift, hj1]
          rw [hlj, hls]
          refine ⟨?_, ?_, ?_⟩
          · by_cases hk0 : k = 0
            · have hM1 : 1 ≤ M := by rw [hk0, pow_zero] at hM_ge; exact hM_ge
              rw [hk0, pow_zero]
              refine mod_ne_of_add_eq (δ := 1) (by omega) (by omega) ?_
              have : M + (3 ^ h - 1) + 1 = 3 ^ h + (M - 1 + 1) := by omega
              rw [this, Nat.add_mod_left]
            · have h3k3 : 3 ≤ 3 ^ k := by
                calc 3 = 3 ^ 1 := by norm_num
                  _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              refine (mod_ne_of_add_eq (δ := 3 ^ k - 2) (by omega) (by omega) ?_).symm
              have : M - 3 ^ k + 1 + (3 ^ k - 2) + 3 ^ h = M + (3 ^ h - 1) := by omega
              rw [← Nat.add_mod_right (M - 3 ^ k + 1 + (3 ^ k - 2)) (3 ^ h), this]
          · refine mod_ne_of_add_eq (δ := 2) (by omega) (by omega) ?_
            have : M + (3 ^ h - 1) + 2 = 3 ^ h + (M + 1) := by omega
            rw [this, Nat.add_mod_left]
          · refine mod_ne_of_add_eq (δ := 3 ^ k + 2) (by omega) (by omega) ?_
            have : M + (3 ^ h - 1) + (3 ^ k + 2) = 3 ^ h + (M + 3 ^ k + 1) := by omega
            rw [this, Nat.add_mod_left]
      -- Dispatch all neighbor pairs `(v, w)` of internal vertex `u`
      rcases huv with ⟨_, hv1 | hv2 | hv3⟩ | ⟨hvp1, hvp2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
      · rcases huw with ⟨_, hw1 | hw2 | hw3⟩ | ⟨hwp1, hwp2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
        · omega
        · rw [(hchild_val v).1 hv1, (hchild_val w).2.1 hw2] at hval; exact h12 hval
        · rw [(hchild_val v).1 hv1, (hchild_val w).2.2 hw3] at hval; exact h13 hval
        · rw [(hchild_val v).1 hv1] at hval; exact (hparent_ne w hwp1 hwp2).1 hval.symm
        · omega
        · omega
      · rcases huw with ⟨_, hw1 | hw2 | hw3⟩ | ⟨hwp1, hwp2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
        · rw [(hchild_val v).2.1 hv2, (hchild_val w).1 hw1] at hval; exact h12 hval.symm
        · omega
        · rw [(hchild_val v).2.1 hv2, (hchild_val w).2.2 hw3] at hval; exact h23 hval
        · rw [(hchild_val v).2.1 hv2] at hval; exact (hparent_ne w hwp1 hwp2).2.1 hval.symm
        · omega
        · omega
      · rcases huw with ⟨_, hw1 | hw2 | hw3⟩ | ⟨hwp1, hwp2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
        · rw [(hchild_val v).2.2 hv3, (hchild_val w).1 hw1] at hval; exact h13 hval.symm
        · rw [(hchild_val v).2.2 hv3, (hchild_val w).2.1 hw2] at hval; exact h23 hval.symm
        · omega
        · rw [(hchild_val v).2.2 hv3] at hval; exact (hparent_ne w hwp1 hwp2).2.2 hval.symm
        · omega
        · omega
      · rcases huw with ⟨_, hw1 | hw2 | hw3⟩ | ⟨hwp1, hwp2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
        · rw [(hchild_val w).1 hw1] at hval; exact (hparent_ne v hvp1 hvp2).1 hval
        · rw [(hchild_val w).2.1 hw2] at hval; exact (hparent_ne v hvp1 hvp2).2.1 hval
        · rw [(hchild_val w).2.2 hw3] at hval; exact (hparent_ne v hvp1 hvp2).2.2 hval
        · rcases hvp2 with h1 | h1 | h1 <;> rcases hwp2 with h2 | h2 | h2 <;> omega
        · omega
        · omega
      · omega
      · omega

/- ## Section 5: Exact arc covers and level-sum identity for `h ≥ 2` -/

private def midpointStart (h : ℕ) (v : Fin (nVerts h)) : ℕ :=
  if v.1 = nTree h then 0
  else if nInternal h ≤ v.1 then
    if h % 2 = 0 then v.1 - nInternal h else (v.1 - nInternal h) + (3 ^ h - 1)
  else
    let j := levelOf' h v.1
    let M := blockMid h v.1
    if j = h - 1 then
      if j % 2 = 1 then M + (3 ^ h - 1) else M + (3 ^ h - 2)
    else
      M - 3 ^ (h - j - 1) + levelShift h (j + 1)

private def midpointLen (h : ℕ) (v : Fin (nVerts h)) : ℕ :=
  if v.1 = nTree h then 3 ^ h
  else if nInternal h ≤ v.1 then 2
  else
    let j := levelOf' h v.1
    if j = h - 1 then 4 else 2 * 3 ^ (h - j - 1) + 1

private lemma midpointLen_le (h : ℕ) (hh : 2 ≤ h) (v : Fin (nVerts h)) :
    midpointLen h v ≤ 3 ^ h := by
  have hD9 : 9 ≤ 3 ^ h := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
  unfold midpointLen
  by_cases h1 : v.1 = nTree h
  · simp [h1]
  · by_cases h2 : nInternal h ≤ v.1
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]
      by_cases h3 : levelOf' h v.1 = h - 1
      · simp only [h3, ↓reduceIte]; omega
      · simp only [h3, ↓reduceIte]
        have hlt := levelOf'_internal_lt h v.1 (by omega)
        set k := h - levelOf' h v.1 - 1
        have hk1 : 1 ≤ k := by omega
        have h3k : 3 ≤ 3 ^ k := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk1
        have h3k_mul3 : 3 * 3 ^ k ≤ 3 ^ h := by
          calc 3 * 3 ^ k = 3 ^ (k + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        omega

private lemma midpoint_arc_cover (h : ℕ) (hh : 2 ≤ h) (v u : Fin (nVerts h))
    (hvu : (ternaryTreeApex h).Adj v u) :
    ∃ r < midpointLen h v, (midpointColor h s(v, u)).1 = (midpointStart h v + r) % 3 ^ h := by
  have hD9 : 9 ≤ 3 ^ h := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  rw [ternaryTreeApex_adj'] at hvu
  by_cases hva : v.1 = nTree h
  · -- Apex
    have hu : nInternal h ≤ u.1 ∧ u.1 < nTree h := by
      rcases hvu with ⟨h1, _⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨_, h1, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have hsub : u.1 - nInternal h < 3 ^ h := by have := nTree_sub_nInternal' h; omega
    refine ⟨u.1 - nInternal h, by simp [midpointLen, hva, hsub], ?_⟩
    rw [Sym2.eq_swap, midpointColor_apex h u v hu.1 hu.2 hva]
    simp [midpointStart, hva, Nat.mod_eq_of_lt hsub]
  · by_cases hvl : nInternal h ≤ v.1
    · -- Leaf
      have hv_lt : v.1 < nTree h := by have := v.2; simp only [nVerts] at this; omega
      have hsub : v.1 - nInternal h < 3 ^ h := by have := nTree_sub_nInternal' h; omega
      rcases hvu with ⟨h1, _⟩ | ⟨hu1, hu2⟩ | ⟨_, _, hua⟩ | ⟨_, _, h1⟩
      · omega
      · -- Parent edge at leaf `v`
        rw [midpointColor_parent h v u hu1 hu2, blockMid_leaf h v.1 hvl hv_lt,
          levelOf'_leaf h v.1 hvl hv_lt]
        by_cases hpar : h % 2 = 0
        · refine ⟨1, by simp [midpointLen, hva, hvl], ?_⟩
          simp [midpointStart, hva, hvl, hpar, levelShift]
        · refine ⟨0, by simp [midpointLen, hva, hvl], ?_⟩
          simp [midpointStart, hva, hvl, hpar, levelShift]
      · -- Apex edge at leaf `v`
        rw [midpointColor_apex h v u hvl hv_lt hua]
        by_cases hpar : h % 2 = 0
        · refine ⟨0, by simp [midpointLen, hva, hvl], ?_⟩
          simp [midpointStart, hva, hvl, hpar, Nat.mod_eq_of_lt hsub]
        · refine ⟨1, by simp [midpointLen, hva, hvl], ?_⟩
          simp only [midpointStart, hva, hvl, hpar, ↓reduceIte]
          have heq : v.1 - nInternal h + (3 ^ h - 1) + 1 = 3 ^ h + (v.1 - nInternal h) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
      · omega
    · -- Internal vertex `v.1 < nInternal h`
      have hv_int : v.1 < nInternal h := by omega
      set j := levelOf' h v.1
      have hj_lt : j < h := levelOf'_internal_lt h v.1 hv_int
      set k := h - j - 1
      set M := blockMid h v.1
      have hM_ge : 3 ^ k ≤ M := blockMid_ge h v.1 hv_int
      by_cases hbot : j = h - 1
      · -- Depth `j = h - 1` (`k = 0`, `3^k = 1`, `len = 4`)
        have hk0 : k = 0 := by omega
        have hM1 : 1 ≤ M := by simpa [hk0] using hM_ge
        have hst : midpointStart h v = if j % 2 = 1 then M + (3 ^ h - 1) else M + (3 ^ h - 2) := by
          simp [midpointStart, hva, hvl, j, M, hbot]
        have hln : midpointLen h v = 4 := by simp [midpointLen, hva, hvl, j, hbot]
        rcases hvu with ⟨_, hu1 | hu2 | hu3⟩ | ⟨hu1, hu2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
        · -- Left child
          rw [midpointColor_child h v u hv_int (Or.inl hu1), hu1,
            levelOf'_child h v.1 1 hv_int le_rfl (by omega)]
          have hm1 : blockMid h (3 * v.1 + 1) = M - 1 := by
            have hbc : blockMid h (3 * v.1 + 1) + 3 ^ k = M := blockMid_child_one h v.1 hv_int
            rw [hk0, pow_zero] at hbc
            omega
          rw [hm1]
          by_cases hodd : j % 2 = 1
          · refine ⟨1, by omega, ?_⟩
            have hj1 : (j + 1) % 2 = 0 := by omega
            simp only [hst, hodd, ↓reduceIte]
            change (M - 1 + levelShift h (j + 1)) % 3 ^ h = (M + (3 ^ h - 1) + 1) % 3 ^ h
            simp only [levelShift, hj1, ↓reduceIte]
            have : M + (3 ^ h - 1) + 1 = 3 ^ h + (M - 1 + 1) := by omega
            rw [this, Nat.add_mod_left]
          · refine ⟨0, by omega, ?_⟩
            have hj1 : (j + 1) % 2 ≠ 0 := by omega
            simp only [hst, hodd, ↓reduceIte]
            change (M - 1 + levelShift h (j + 1)) % 3 ^ h = (M + (3 ^ h - 2) + 0) % 3 ^ h
            simp only [levelShift, hj1, ↓reduceIte]
            congr 1; omega
        · -- Middle child
          rw [midpointColor_child h v u hv_int (Or.inr (Or.inl hu2)), hu2,
            levelOf'_child h v.1 2 hv_int (by omega) (by omega), blockMid_child_two h v.1 hv_int]
          by_cases hodd : j % 2 = 1
          · refine ⟨2, by omega, ?_⟩
            have hj1 : (j + 1) % 2 = 0 := by omega
            simp only [hst, hodd, ↓reduceIte]
            change (M + levelShift h (j + 1)) % 3 ^ h = (M + (3 ^ h - 1) + 2) % 3 ^ h
            simp only [levelShift, hj1, ↓reduceIte]
            have : M + (3 ^ h - 1) + 2 = 3 ^ h + (M + 1) := by omega
            rw [this, Nat.add_mod_left]
          · refine ⟨1, by omega, ?_⟩
            have hj1 : (j + 1) % 2 ≠ 0 := by omega
            simp only [hst, hodd, ↓reduceIte]
            change (M + levelShift h (j + 1)) % 3 ^ h = (M + (3 ^ h - 2) + 1) % 3 ^ h
            simp only [levelShift, hj1, ↓reduceIte]
            congr 1; omega
        · -- Right child
          rw [midpointColor_child h v u hv_int (Or.inr (Or.inr hu3)), hu3,
            levelOf'_child h v.1 3 hv_int (by omega) le_rfl, blockMid_child_three h v.1 hv_int]
          by_cases hodd : j % 2 = 1
          · refine ⟨3, by omega, ?_⟩
            have hj1 : (j + 1) % 2 = 0 := by omega
            simp only [hst, hodd, ↓reduceIte]
            change (M + 3 ^ k + levelShift h (j + 1)) % 3 ^ h = (M + (3 ^ h - 1) + 3) % 3 ^ h
            simp only [levelShift, hj1, ↓reduceIte, hk0, pow_zero]
            have : M + (3 ^ h - 1) + 3 = 3 ^ h + (M + 1 + 1) := by omega
            rw [this, Nat.add_mod_left]
          · refine ⟨2, by omega, ?_⟩
            have hj1 : (j + 1) % 2 ≠ 0 := by omega
            simp only [hst, hodd, ↓reduceIte]
            change (M + 3 ^ k + levelShift h (j + 1)) % 3 ^ h = (M + (3 ^ h - 2) + 2) % 3 ^ h
            simp only [levelShift, hj1, ↓reduceIte, hk0, pow_zero]
            have h1 : M + 1 + (3 ^ h - 1) = 3 ^ h + M := by omega
            have h2 : M + (3 ^ h - 2) + 2 = 3 ^ h + M := by omega
            rw [h1, h2]
        · -- Parent edge at depth `j = h - 1`
          rw [midpointColor_parent h v u hu1 hu2]
          by_cases hodd : j % 2 = 1
          · refine ⟨0, by omega, ?_⟩
            have hj0 : j % 2 ≠ 0 := by omega
            simp only [hst, hodd, ↓reduceIte]
            change (M + levelShift h j) % 3 ^ h = (M + (3 ^ h - 1) + 0) % 3 ^ h
            simp [levelShift, hj0]
          · refine ⟨3, by omega, ?_⟩
            have hj0 : j % 2 = 0 := by omega
            simp only [hst, hodd, ↓reduceIte]
            change (M + levelShift h j) % 3 ^ h = (M + (3 ^ h - 2) + 3) % 3 ^ h
            simp only [levelShift, hj0, ↓reduceIte]
            have : M + (3 ^ h - 2) + 3 = 3 ^ h + (M + 1) := by omega
            rw [this, Nat.add_mod_left]
        · omega
        · omega
      · -- Upper internal vertex `j ≤ h - 2` (`k ≥ 1`, `3^k ≥ 3`, `len = 2 * 3^k + 1`)
        have hk1 : 1 ≤ k := by omega
        have h3k3 : 3 ≤ 3 ^ k := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk1
        have hst : midpointStart h v = M - 3 ^ k + levelShift h (j + 1) := by
          simp [midpointStart, hva, hvl, j, k, M, hbot]
        have hln : midpointLen h v = 2 * 3 ^ k + 1 := by
          simp [midpointLen, hva, hvl, j, k, hbot]
        rcases hvu with ⟨_, hu1 | hu2 | hu3⟩ | ⟨hu1, hu2⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
        · -- Left child: offset `0`
          refine ⟨0, by omega, ?_⟩
          rw [midpointColor_child h v u hv_int (Or.inl hu1), hu1,
            levelOf'_child h v.1 1 hv_int le_rfl (by omega), hst]
          have hm1 : blockMid h (3 * v.1 + 1) = M - 3 ^ k := by
            have hbc : blockMid h (3 * v.1 + 1) + 3 ^ k = M := blockMid_child_one h v.1 hv_int
            omega
          change (blockMid h (3 * v.1 + 1) + levelShift h (j + 1)) % 3 ^ h =
            (M - 3 ^ k + levelShift h (j + 1) + 0) % 3 ^ h
          rw [hm1, add_zero]
        · -- Middle child: offset `3^k`
          refine ⟨3 ^ k, by omega, ?_⟩
          rw [midpointColor_child h v u hv_int (Or.inr (Or.inl hu2)), hu2,
            levelOf'_child h v.1 2 hv_int (by omega) (by omega),
            blockMid_child_two h v.1 hv_int, hst]
          change (M + levelShift h (j + 1)) % 3 ^ h =
            (M - 3 ^ k + levelShift h (j + 1) + 3 ^ k) % 3 ^ h
          congr 1; omega
        · -- Right child: offset `2 * 3^k`
          refine ⟨2 * 3 ^ k, by omega, ?_⟩
          rw [midpointColor_child h v u hv_int (Or.inr (Or.inr hu3)), hu3,
            levelOf'_child h v.1 3 hv_int (by omega) le_rfl,
            blockMid_child_three h v.1 hv_int, hst]
          change (M + 3 ^ k + levelShift h (j + 1)) % 3 ^ h =
            (M - 3 ^ k + levelShift h (j + 1) + 2 * 3 ^ k) % 3 ^ h
          congr 1; omega
        · -- Parent edge: offset `3^k - 2` if `j` odd (`s = 1`), or `3^k + 2` if `j` even (`s = D - 1`)
          rw [midpointColor_parent h v u hu1 hu2]
          by_cases hpar : j % 2 = 0
          · refine ⟨3 ^ k + 2, by omega, ?_⟩
            have hj1 : (j + 1) % 2 ≠ 0 := by omega
            rw [hst]
            change (M + levelShift h j) % 3 ^ h =
              (M - 3 ^ k + levelShift h (j + 1) + (3 ^ k + 2)) % 3 ^ h
            simp only [levelShift, hpar, hj1, ↓reduceIte]
            have : M - 3 ^ k + (3 ^ h - 1) + (3 ^ k + 2) = 3 ^ h + (M + 1) := by omega
            rw [this, Nat.add_mod_left]
          · refine ⟨3 ^ k - 2, by omega, ?_⟩
            have hj1 : (j + 1) % 2 = 0 := by omega
            rw [hst]
            change (M + levelShift h j) % 3 ^ h =
              (M - 3 ^ k + levelShift h (j + 1) + (3 ^ k - 2)) % 3 ^ h
            simp only [levelShift, hpar, hj1, ↓reduceIte]
            have : M - 3 ^ k + 1 + (3 ^ k - 2) + 3 ^ h = M + (3 ^ h - 1) := by omega
            rw [← Nat.add_mod_right (M - 3 ^ k + 1 + (3 ^ k - 2)) (3 ^ h), this]
        · omega
        · omega

/-- Induction identity for the sum of per-vertex excesses over internal depths `1 ≤ j < m`. -/
private lemma level_excess_sum (h m : ℕ) (hm1 : 1 ≤ m) (hmh : m + 1 ≤ h) :
    2 * (∑ v ∈ Finset.Ico 1 (repunit3 m), (2 * 3 ^ (h - levelOf' h v - 1) - 3)) + 3 ^ (m + 1) =
    4 * (m - 1) * 3 ^ (h - 1) + 9 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [repunit3]
    · have hm_ge : 1 ≤ m := by omega
      have hih := ih hm_ge (by omega)
      have hle : repunit3 m ≤ repunit3 (m + 1) := repunit3_mono' (Nat.le_succ m)
      have h1le : 1 ≤ repunit3 m := by
        have := repunit3_mono' hm_ge; simpa [repunit3] using this
      rw [← Finset.sum_Ico_consecutive _ h1le hle]
      have hslice :
          ∑ v ∈ Finset.Ico (repunit3 m) (repunit3 (m + 1)), (2 * 3 ^ (h - levelOf' h v - 1) - 3) =
          3 ^ m * (2 * 3 ^ (h - m - 1) - 3) := by
        have hcongr :
            ∑ v ∈ Finset.Ico (repunit3 m) (repunit3 (m + 1)), (2 * 3 ^ (h - levelOf' h v - 1) - 3) =
            ∑ _v ∈ Finset.Ico (repunit3 m) (repunit3 (m + 1)), (2 * 3 ^ (h - m - 1) - 3) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [Finset.mem_Ico] at hv
          rw [levelOf'_eq_of_bounds (by omega) hv.1 hv.2]
        rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        have hcard : repunit3 (m + 1) - repunit3 m = 3 ^ m := by
          have := repunit3_succ_eq m; omega
        rw [hcard]
      rw [hslice]
      have hpow_mul : 3 ^ m * 3 ^ (h - m - 1) = 3 ^ (h - 1) := by
        rw [← pow_add, show m + (h - m - 1) = h - 1 by omega]
      have hpow_ge : 3 ≤ 2 * 3 ^ (h - m - 1) := by
        have : 3 ≤ 3 ^ (h - m - 1) := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (h - m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hterm : 3 ^ m * (2 * 3 ^ (h - m - 1) - 3) + 3 ^ (m + 1) = 2 * 3 ^ (h - 1) := by
        rw [Nat.mul_sub_left_distrib, show 3 ^ m * (2 * 3 ^ (h - m - 1)) = 2 * 3 ^ (h - 1) by
          linarith [hpow_mul]]
        have h3m1 : 3 ^ m * 3 = 3 ^ (m + 1) := by rw [pow_succ]
        have hle_t : 3 ^ (m + 1) ≤ 2 * 3 ^ (h - 1) := by
          calc 3 ^ (m + 1) ≤ 3 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ 2 * 3 ^ (h - 1) := by omega
        omega
      have hpow_next : 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by rw [pow_succ, mul_comm]
      have hmul_sub : 4 * (m - 1) * 3 ^ (h - 1) + 4 * 3 ^ (h - 1) = 4 * m * 3 ^ (h - 1) := by
        have : 4 * (m - 1) + 4 = 4 * m := by omega
        calc 4 * (m - 1) * 3 ^ (h - 1) + 4 * 3 ^ (h - 1)
            = (4 * (m - 1) + 4) * 3 ^ (h - 1) := by ring
          _ = 4 * m * 3 ^ (h - 1) := by rw [this]
      rw [Nat.add_sub_cancel]
      linarith

/-- Midpoint-shift upper bound `2 · def_c(G_h) ≤ (4h - 7) · 3^(h - 1) + 5` for every `h ≥ 2`,
stated without division or subtraction (multiplied by `3`): some `d` satisfies
`CyclicDeficiencyLe (ternaryTreeApex h) d` and `6 * d + 7 * 3 ^ h ≤ 4 * h * 3 ^ h + 15`. -/
theorem cyclic_deficiency_ternaryTreeApex_le (h : ℕ) (hh : 2 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧
      6 * d + 7 * 3 ^ h ≤ 4 * h * 3 ^ h + 15 := by
  let d := ∑ v : Fin (nVerts h), (midpointLen h v - (ternaryTreeApex h).degree v)
  refine ⟨d, ?_, ?_⟩
  · exact ⟨3 ^ h, Nat.one_le_pow h 3 (by omega), midpointColor h, midpointColor_proper h hh,
      midpointStart h, midpointLen h, midpointLen_le h hh, midpoint_arc_cover h hh, le_rfl⟩
  · -- Reindex `d` onto `Finset.range (nVerts h)` and partition into `{0}`, `Ico 1 (repunit3 (h - 1))`,
    -- and the zero-excess remainder `Ico (repunit3 (h - 1)) (nVerts h)`.
    have hD_pos : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by omega)
    have h1_le_rm : 1 ≤ repunit3 (h - 1) := by
      have := repunit3_mono' (show 1 ≤ h - 1 by omega)
      simpa [repunit3] using this
    have hrm_le_nv : repunit3 (h - 1) ≤ nVerts h := by
      have h1 : repunit3 (h - 1) ≤ nInternal h := repunit3_mono' (by omega)
      have h2 : nInternal h ≤ nTree h := repunit3_mono' (Nat.le_succ h)
      simp only [nVerts]; omega
    let excess : ℕ → ℕ := fun v =>
      if hv : v < nVerts h then
        midpointLen h ⟨v, hv⟩ - (ternaryTreeApex h).degree ⟨v, hv⟩
      else 0
    have hd_eq : d = ∑ v ∈ Finset.range (nVerts h), excess v := by
      dsimp only [d]
      refine Finset.sum_bij (fun (v : Fin (nVerts h)) _ => v.1) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_range.2 v.2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      · intro v _; simp [excess, v.2]
    rw [hd_eq, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive excess (Nat.zero_le (repunit3 (h - 1))) hrm_le_nv,
        ← Finset.sum_Ico_consecutive excess (Nat.zero_le 1) h1_le_rm]
    have hroot : ∑ v ∈ Finset.Ico 0 1, excess v = 2 * 3 ^ (h - 1) - 2 := by
      have hI : Finset.Ico 0 1 = {0} := by decide
      rw [hI, Finset.sum_singleton]
      have h0lt : 0 < nVerts h := by simp [nVerts]
      simp only [excess, h0lt, ↓reduceDIte]
      have h0a : (0 : ℕ) ≠ nTree h := by
        have := repunit3_mono' (show 1 ≤ h + 1 by omega)
        simp only [nTree, repunit3] at this ⊢; omega
      have h0l : ¬ nInternal h ≤ 0 := by
        have := repunit3_mono' (show 1 ≤ h by omega)
        simp only [nInternal, repunit3] at this ⊢; omega
      have h0j : levelOf' h 0 = 0 := levelOf'_zero h
      have h0b : ¬ (0 : ℕ) = h - 1 := by omega
      have hln0 : midpointLen h ⟨0, h0lt⟩ = 2 * 3 ^ (h - 1) + 1 := by
        simp [midpointLen, h0a, h0l, h0j, h0b]
      rw [hln0, degree_root' h (by omega)]
      omega
    have hmid :
        ∑ v ∈ Finset.Ico 1 (repunit3 (h - 1)), excess v =
        ∑ v ∈ Finset.Ico 1 (repunit3 (h - 1)), (2 * 3 ^ (h - levelOf' h v - 1) - 3) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_Ico] at hv
      have hv_int : v < nInternal h := lt_of_lt_of_le hv.2 (repunit3_mono' (by omega))
      have hv_lt : v < nVerts h := by
        have h2 : nInternal h ≤ nTree h := repunit3_mono' (Nat.le_succ h)
        simp only [nVerts]; omega
      have hva : v ≠ nTree h := by
        have h2 : nInternal h ≤ nTree h := repunit3_mono' (Nat.le_succ h)
        omega
      have hvl : ¬ nInternal h ≤ v := by omega
      have hj_lt : levelOf' h v < h - 1 := by
        have hb := levelOf'_bounds h v (lt_trans hv_int (repunit3_strictMono' (Nat.lt_succ_self h)))
        by_contra hge
        have : repunit3 (h - 1) ≤ repunit3 (levelOf' h v) := repunit3_mono' (by omega)
        omega
      have hjb : levelOf' h v ≠ h - 1 := ne_of_lt hj_lt
      simp only [excess, hv_lt, ↓reduceDIte]
      have hln : midpointLen h ⟨v, hv_lt⟩ = 2 * 3 ^ (h - levelOf' h v - 1) + 1 := by
        simp [midpointLen, hva, hvl, hjb]
      rw [hln, degree_internal' h ⟨v, hv_lt⟩ hv.1 hv_int]
      omega
    have htail : ∑ v ∈ Finset.Ico (repunit3 (h - 1)) (nVerts h), excess v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [Finset.mem_Ico] at hv
      have hv_lt : v < nVerts h := hv.2
      simp only [excess, hv_lt, ↓reduceDIte]
      by_cases hva : v = nTree h
      · have hveq : (⟨v, hv_lt⟩ : Fin (nVerts h)) = ⟨nTree h, by simp [nVerts]⟩ := Fin.ext hva
        rw [hveq, degree_apex' h]
        simp [midpointLen]
      · by_cases hvl : nInternal h ≤ v
        · have hv_nt : v < nTree h := by simp only [nVerts] at hv_lt; omega
          rw [degree_leaf' h (by omega) ⟨v, hv_lt⟩ hvl hv_nt]
          simp [midpointLen, hva, hvl]
        · have hv_int : v < nInternal h := by omega
          have hj_eq : levelOf' h v = h - 1 :=
            levelOf'_eq_of_bounds (by omega) hv.1 (by simpa [nInternal, show h - 1 + 1 = h by omega] using hv_int)
          have hv1 : 1 ≤ v := le_trans h1_le_rm hv.1
          rw [degree_internal' h ⟨v, hv_lt⟩ hv1 hv_int]
          simp [midpointLen, hva, hvl, hj_eq]
    rw [hroot, hmid, htail, add_zero]
    have hsum := level_excess_sum h (h - 1) (by omega) (by omega)
    have h3h : 3 ^ h = 3 * 3 ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ, mul_comm]
    have h3hm : 3 ^ (h - 1 + 1) = 3 ^ h := by congr 1; omega
    rw [h3hm] at hsum
    have h3hm1_ge : 3 ≤ 3 ^ (h - 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul_h : 4 * (h - 1 - 1) * 3 ^ (h - 1) + 8 * 3 ^ (h - 1) = 4 * h * 3 ^ (h - 1) := by
      have : 4 * (h - 1 - 1) + 8 = 4 * h := by omega
      calc 4 * (h - 1 - 1) * 3 ^ (h - 1) + 8 * 3 ^ (h - 1)
          = (4 * (h - 1 - 1) + 8) * 3 ^ (h - 1) := by ring
        _ = 4 * h * 3 ^ (h - 1) := by rw [this]
    have h4h : 4 * h * 3 ^ h = 3 * (4 * h * 3 ^ (h - 1)) := by rw [h3h]; ring
    omega

/-- Asymptotic upper bound `3 · def_c(G_h) ≤ 2h · 3^h` for every `h ≥ 1` (zero `+ O(3^h)` error
term): some `d` satisfies `CyclicDeficiencyLe (ternaryTreeApex h) d` and `3 * d ≤ 2 * h * 3 ^ h`. -/
theorem cyclic_deficiency_ternaryTreeApex_le_linear (h : ℕ) (hh : 1 ≤ h) :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex h) d ∧
      3 * d ≤ 2 * h * 3 ^ h := by
  by_cases h1 : h = 1
  · subst h1
    exact ⟨0, cyclic_deficiency_ternaryTreeApex_one, by decide⟩
  · obtain ⟨d, hd, hle⟩ := cyclic_deficiency_ternaryTreeApex_le h (by omega)
    have h9 : 9 ≤ 3 ^ h := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 4 * h * 3 ^ h = 2 * (2 * h * 3 ^ h) := by ring
    exact ⟨d, hd, by omega⟩

end CyclicDeficiency
