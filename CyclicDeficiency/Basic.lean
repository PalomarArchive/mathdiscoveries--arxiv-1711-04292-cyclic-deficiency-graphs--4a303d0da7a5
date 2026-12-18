module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CyclicDeficiency.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Disproof of Conjecture 5.4 (Asratian, Casselgren, and Petrosyan, arXiv:1711.04292v1)

We prove `¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], CyclicDeficiencyLe G n)`.

For any height `h ≥ 1`, let `G_h = ternaryTreeApex h` be the planar bipartite simple graph formed
from the complete ternary tree `T_{3,h}` of height `h` (`(3^(h+1) - 1) / 2` vertices, `3^h` leaves)
plus one apex vertex adjacent to all `3^h` leaves, so `|V(G_h)| = (3^(h+1) + 1) / 2`.
We prove `2 * def_c(G_h) ≥ (h - 5) * 3^h + 5` (`cyclic_deficiency_ternaryTreeApex_ge`), whereas
`2 * |V(G_h)| = 3 * 3^h + 1`; so `def_c(G_h) > |V(G_h)|` for every `h ≥ 8`. At `h = 8`, `G_8`
has `9842` vertices and `def_c(G_8) ≥ 9844`.

Proof outline: the `3^h` apex-leaf colors are distinct; for each leaf color `c_i` and its partner
`c_{i+a}` (`a = (3^h - 1) / 2`), the tree vertices whose cyclic arcs cover a cycle edge at
`c_i` or `c_{i+a}` number at least `h` (a signed ternary digit weight bound); double
counting over the `3^h` leaf colors bounds `∑_{w ∈ tree} (len w - 1)` from below.
-/

@[expose] public section

namespace CyclicDeficiency
/- ## Section 1: Signed ternary digit weight lower bound -/

private lemma repunit3_formula (h : ℕ) : 2 * repunit3 h + 1 = 3 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [repunit3, pow_succ]
    omega

private lemma repunit3_mono {a b : ℕ} (hab : a ≤ b) : repunit3 a ≤ repunit3 b := by
  have h1 := repunit3_formula a
  have h2 := repunit3_formula b
  have hpow : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hab
  omega

private lemma repunit3_strictMono {a b : ℕ} (hab : a < b) : repunit3 a < repunit3 b := by
  have h1 := repunit3_formula a
  have h2 := repunit3_formula b
  have hpow : 3 ^ a < 3 ^ b := Nat.pow_lt_pow_right (by omega) hab
  omega

private def ValidDigits (L : List (ℤ × ℕ)) : Prop :=
  ∀ p ∈ L, -2 ≤ p.1 ∧ p.1 ≤ 2

private def evalTernary (L : List (ℤ × ℕ)) : ℤ :=
  (L.map (fun p => p.1 * (3 : ℤ) ^ p.2)).sum

private def zeroCount (L : List (ℤ × ℕ)) : ℕ :=
  L.countP (fun p => decide (p.2 = 0))

private lemma validDigits_of_perm {L M : List (ℤ × ℕ)} (h : L.Perm M) :
    ValidDigits L ↔ ValidDigits M := by
  constructor <;> intro hv p hp
  · exact hv p (h.mem_iff.mpr hp)
  · exact hv p (h.mem_iff.mp hp)

private lemma evalTernary_of_perm {L M : List (ℤ × ℕ)} (h : L.Perm M) :
    evalTernary L = evalTernary M := by
  exact (h.map _).sum_eq

private lemma zeroCount_of_perm {L M : List (ℤ × ℕ)} (h : L.Perm M) :
    zeroCount L = zeroCount M := by
  exact h.countP_eq _

private lemma exists_perm_cons_zero {L : List (ℤ × ℕ)} (h : 1 ≤ zeroCount L) :
    ∃ (d : ℤ) (R : List (ℤ × ℕ)), L.Perm ((d, 0) :: R) := by
  have hpos : 0 < L.countP (fun p => decide (p.2 = 0)) := by simpa [zeroCount] using h
  rw [List.countP_pos_iff] at hpos
  rcases hpos with ⟨⟨d, e⟩, hmem, he⟩
  have he0 : e = 0 := by simpa using he
  subst he0
  exact ⟨d, L.erase (d, 0), List.perm_cons_erase hmem⟩

private lemma exists_perm_two_zeros {L : List (ℤ × ℕ)} (h : 2 ≤ zeroCount L) :
    ∃ (d₁ d₂ : ℤ) (R : List (ℤ × ℕ)), L.Perm ((d₁, 0) :: (d₂, 0) :: R) := by
  obtain ⟨d₁, L₁, hp₁⟩ := exists_perm_cons_zero (by omega : 1 ≤ zeroCount L)
  have hz₁ : zeroCount L = 1 + zeroCount L₁ := by
    rw [zeroCount_of_perm hp₁]
    simp [zeroCount]
    omega
  obtain ⟨d₂, R, hp₂⟩ := exists_perm_cons_zero (by omega : 1 ≤ zeroCount L₁)
  exact ⟨d₁, d₂, R, hp₁.trans (hp₂.cons _)⟩

private lemma normalize_zeros :
    ∀ (k : ℕ) (L : List (ℤ × ℕ)), zeroCount L = k → ValidDigits L →
      ∃ L' : List (ℤ × ℕ),
        ValidDigits L' ∧ L'.length ≤ L.length ∧ evalTernary L' = evalTernary L ∧ zeroCount L' ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro L hk hL
    by_cases hle : k ≤ 1
    · exact ⟨L, hL, le_rfl, rfl, by omega⟩
    · obtain ⟨d₁, d₂, R, hperm⟩ := exists_perm_two_zeros (by omega : 2 ≤ zeroCount L)
      have hV := (validDigits_of_perm hperm).mp hL
      have hd₁ : -2 ≤ d₁ ∧ d₁ ≤ 2 := hV (d₁, 0) (by simp)
      have hd₂ : -2 ≤ d₂ ∧ d₂ ≤ 2 := hV (d₂, 0) (by simp)
      have hVR : ValidDigits R := fun p hp => hV p (by simp [hp])
      have hlen : L.length = R.length + 2 := by
        rw [hperm.length_eq]; simp
      have heval : evalTernary L = d₁ + d₂ + evalTernary R := by
        rw [evalTernary_of_perm hperm]
        simp [evalTernary]
        ring
      have hz : k = zeroCount R + 2 := by
        rw [← hk, zeroCount_of_perm hperm]
        simp [zeroCount]
      let L₁ : List (ℤ × ℕ) :=
        if d₁ + d₂ = 0 then R
        else if -2 ≤ d₁ + d₂ ∧ d₁ + d₂ ≤ 2 then (d₁ + d₂, 0) :: R
        else if d₁ + d₂ = 3 then (1, 1) :: R
        else if d₁ + d₂ = -3 then (-1, 1) :: R
        else if d₁ + d₂ = 4 then (1, 1) :: (1, 0) :: R
        else (-1, 1) :: (-1, 0) :: R
      have hL₁_valid : ValidDigits L₁ := by
        dsimp only [L₁]
        split_ifs with h0 h1 h2 h3 h4
        · exact hVR
        · intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | hp; · exact h1
          · exact hVR p hp
        · intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | hp; · omega
          · exact hVR p hp
        · intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | hp; · omega
          · exact hVR p hp
        · intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hp <;> first | omega | exact hVR p hp
        · intro p hp; simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hp <;> first | omega | exact hVR p hp
      have hL₁_len : L₁.length ≤ L.length := by
        dsimp only [L₁]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
      have hL₁_eval : evalTernary L₁ = evalTernary L := by
        rw [heval]
        dsimp only [L₁]
        split_ifs with h0 h1 h2 h3 h4 <;> simp [evalTernary] <;> omega
      have hL₁_zc : zeroCount L₁ < k := by
        rw [hz]
        dsimp only [L₁]
        split_ifs <;> simp [zeroCount]
      obtain ⟨L', hV', hlen', heval', hzc'⟩ := ih (zeroCount L₁) hL₁_zc L₁ rfl hL₁_valid
      exact ⟨L', hV', hlen'.trans hL₁_len, heval'.trans hL₁_eval, hzc'⟩

private lemma evalTernary_shift (R : List (ℤ × ℕ)) (hR : zeroCount R = 0) :
    evalTernary R = 3 * evalTernary (R.map (fun p => (p.1, p.2 - 1))) := by
  induction R with
  | nil => simp [evalTernary]
  | cons p tl ih =>
    have h0 : p.2 ≠ 0 := by
      intro hpe
      have : 1 ≤ zeroCount (p :: tl) := by
        simp [zeroCount, hpe]
      omega
    have htl : zeroCount tl = 0 := by
      simp only [zeroCount, List.countP_cons, decide_eq_true_eq, h0, ↓reduceIte] at hR
      exact hR
    have hpow : (3 : ℤ) ^ p.2 = 3 * (3 : ℤ) ^ (p.2 - 1) := by
      cases hp2 : p.2 with
      | zero => exact absurd hp2 h0
      | succ e => simp [pow_succ, mul_comm]
    simp only [evalTernary, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih htl, hpow]
    ring

private def IsTarget (h : ℕ) (x : ℤ) : Prop :=
  x = (repunit3 h : ℤ) ∨ x = -(repunit3 h : ℤ) ∨
  x = (repunit3 h : ℤ) + 1 ∨ x = -((repunit3 h : ℤ) + 1)

private lemma ternary_weight_lower_bound (h : ℕ) (hh : 1 ≤ h) :
    ∀ L : List (ℤ × ℕ), ValidDigits L → IsTarget h (evalTernary L) → h ≤ L.length := by
  induction h with
  | zero => omega
  | succ h ih =>
    intro L hL hT
    by_cases hh0 : h = 0
    · subst hh0
      have hne : evalTernary L ≠ 0 := by
        rcases hT with h1 | h1 | h1 | h1 <;> simp [repunit3] at h1 <;> omega
      cases L with
      | nil => simp [evalTernary] at hne
      | cons _ _ => simp
    · obtain ⟨L', hV', hlen', heval', hzc'⟩ := normalize_zeros (zeroCount L) L rfl hL
      rw [← heval'] at hT
      have hzc_pos : 1 ≤ zeroCount L' := by
        by_contra h0
        have hz0 : zeroCount L' = 0 := by omega
        have hdiv := evalTernary_shift L' hz0
        have hr : (repunit3 (h + 1) : ℤ) = 3 * (repunit3 h : ℤ) + 1 := by
          simp [repunit3]
        rcases hT with h1 | h1 | h1 | h1 <;> omega
      obtain ⟨d, R, hperm⟩ := exists_perm_cons_zero hzc_pos
      have hzcR : zeroCount R = 0 := by
        have h1 : zeroCount L' = 1 + zeroCount R := by
          rw [zeroCount_of_perm hperm]; simp [zeroCount]; omega
        omega
      have hVR : ValidDigits R := fun p hp => (validDigits_of_perm hperm).mp hV' p (by simp [hp])
      have hd : -2 ≤ d ∧ d ≤ 2 := (validDigits_of_perm hperm).mp hV' (d, 0) (by simp)
      let R' := R.map (fun p => (p.1, p.2 - 1))
      have hVR' : ValidDigits R' := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact hVR q hq
      have heval_eq : evalTernary L' = d + 3 * evalTernary R' := by
        rw [evalTernary_of_perm hperm]
        simp only [evalTernary, List.map_cons, List.sum_cons, pow_zero, mul_one]
        have hsh := evalTernary_shift R hzcR
        simp only [evalTernary] at hsh
        rw [hsh]
      have hT' : IsTarget h (evalTernary R') := by
        have hr : (repunit3 (h + 1) : ℤ) = 3 * (repunit3 h : ℤ) + 1 := by
          simp [repunit3]
        rcases hT with h1 | h1 | h1 | h1
        · rw [heval_eq, hr] at h1
          have : evalTernary R' = (repunit3 h : ℤ) ∨ evalTernary R' = (repunit3 h : ℤ) + 1 := by omega
          rcases this with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inl h2))
        · rw [heval_eq, hr] at h1
          have : evalTernary R' = -(repunit3 h : ℤ) ∨ evalTernary R' = -((repunit3 h : ℤ) + 1) := by omega
          rcases this with h2 | h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inr h2))
        · rw [heval_eq, hr] at h1
          have : evalTernary R' = (repunit3 h : ℤ) ∨ evalTernary R' = (repunit3 h : ℤ) + 1 := by omega
          rcases this with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inl h2))
        · rw [heval_eq, hr] at h1
          have : evalTernary R' = -(repunit3 h : ℤ) ∨ evalTernary R' = -((repunit3 h : ℤ) + 1) := by omega
          rcases this with h2 | h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inr h2))
      have hlen_R' : h ≤ R'.length := ih (by omega) R' hVR' hT'
      have hlen_L' : L'.length = R'.length + 1 := by
        rw [hperm.length_eq]; simp [R']
      omega

/- ## Section 2: Complete ternary tree + apex graph `ternaryTreeApex h` -/

/-- Parent–child edges of the complete ternary tree, and apex–leaf edges. -/
def treeAdj (h : ℕ) (u v : Fin (nVerts h)) : Prop :=
  (u.1 < nInternal h ∧ (v.1 = 3 * u.1 + 1 ∨ v.1 = 3 * u.1 + 2 ∨ v.1 = 3 * u.1 + 3)) ∨
  (v.1 < nInternal h ∧ (u.1 = 3 * v.1 + 1 ∨ u.1 = 3 * v.1 + 2 ∨ u.1 = 3 * v.1 + 3)) ∨
  (nInternal h ≤ u.1 ∧ u.1 < nTree h ∧ v.1 = nTree h) ∨
  (nInternal h ≤ v.1 ∧ v.1 < nTree h ∧ u.1 = nTree h)

instance instDecidableRelTreeAdj (h : ℕ) : DecidableRel (treeAdj h) := fun u v => by
  unfold treeAdj; infer_instance

/-- The `fromRel` graph `ternaryTreeApex h` has exactly the symmetric relation `treeAdj h` as its
adjacency (`treeAdj` is irreflexive, so `fromRel`'s `u ≠ v` conjunct adds nothing). -/
private theorem ternaryTreeApex_adj (h : ℕ) (u v : Fin (nVerts h)) :
    (ternaryTreeApex h).Adj u v ↔ treeAdj h u v := by
  simp only [ternaryTreeApex, SimpleGraph.fromRel_adj, treeAdj, ne_eq, Fin.ext_iff]
  constructor <;> intro hx <;> omega

private lemma nTree_eq (h : ℕ) : nTree h = 3 * nInternal h + 1 := rfl

private lemma nTree_sub_nInternal (h : ℕ) : nTree h - nInternal h = 3 ^ h := by
  have h1 := repunit3_formula h
  simp only [nTree, nInternal, repunit3]
  omega

private lemma two_mul_nVerts (h : ℕ) : 2 * nVerts h = 3 * 3 ^ h + 1 := by
  have h1 := repunit3_formula (h + 1)
  simp only [nVerts, nTree, pow_succ] at h1 ⊢
  omega

private def mkV (h : ℕ) (k : ℕ) (hk : k < nVerts h) : Fin (nVerts h) := ⟨k, hk⟩

private lemma degree_root (h : ℕ) (hh : 1 ≤ h) :
    (ternaryTreeApex h).degree ⟨0, by simp [nVerts]⟩ = 3 := by
  have hni : 1 ≤ nInternal h := by
    have h1 := repunit3_mono hh
    simpa [nInternal, repunit3] using h1
  have hnt : 4 ≤ nTree h := by
    simp only [nTree, nInternal, repunit3] at hni ⊢; omega
  let v0 : Fin (nVerts h) := ⟨0, by simp [nVerts]⟩
  let v1 : Fin (nVerts h) := ⟨1, by simp [nVerts]; omega⟩
  let v2 : Fin (nVerts h) := ⟨2, by simp [nVerts]; omega⟩
  let v3 : Fin (nVerts h) := ⟨3, by simp [nVerts]; omega⟩
  have hnf : (ternaryTreeApex h).neighborFinset v0 = {v1, v2, v3} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, v0, v1, v2, v3]
    rw [ternaryTreeApex_adj]
    unfold treeAdj
    dsimp only
    constructor
    · intro hw
      rcases hw with ⟨_, h1 | h1 | h1⟩ | ⟨_, h1 | h1 | h1⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩ <;> omega
    · intro hw
      rcases hw with h1 | h1 | h1 <;> [left; left; left] <;> exact ⟨by omega, by omega⟩
  rw [SimpleGraph.degree, hnf]
  have h12 : v1 ≠ v2 := by simp [v1, v2]
  have h13 : v1 ≠ v3 := by simp [v1, v3]
  have h23 : v2 ≠ v3 := by simp [v2, v3]
  simp [h12, h13, h23]

private lemma degree_internal (h : ℕ) (u : Fin (nVerts h)) (hu1 : 1 ≤ u.1) (hu2 : u.1 < nInternal h) :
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
    rw [ternaryTreeApex_adj]
    unfold treeAdj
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

private lemma degree_leaf (h : ℕ) (hh : 1 ≤ h) (u : Fin (nVerts h))
    (hu1 : nInternal h ≤ u.1) (hu2 : u.1 < nTree h) :
    (ternaryTreeApex h).degree u = 2 := by
  have hni : 1 ≤ nInternal h := by
    have h1 := repunit3_mono hh
    simpa [nInternal, repunit3] using h1
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  let vp : Fin (nVerts h) := ⟨(u.1 - 1) / 3, by simp [nVerts]; omega⟩
  let va : Fin (nVerts h) := ⟨nTree h, by simp [nVerts]⟩
  have hnf : (ternaryTreeApex h).neighborFinset u = {vp, va} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, vp, va]
    rw [ternaryTreeApex_adj]
    unfold treeAdj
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

private def treeFinset (h : ℕ) : Finset (Fin (nVerts h)) :=
  Finset.univ.filter (fun w : Fin (nVerts h) => w.1 < nTree h)

private lemma degree_tree_ge_two (h : ℕ) (hh : 1 ≤ h) (w : Fin (nVerts h)) (hw : w ∈ treeFinset h) :
    2 ≤ (ternaryTreeApex h).degree w := by
  simp only [treeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  by_cases h0 : w.1 = 0
  · have hweq : w = ⟨0, by simp [nVerts]⟩ := Fin.ext h0
    rw [hweq, degree_root h hh]; omega
  · by_cases hi : w.1 < nInternal h
    · rw [degree_internal h w (by omega) hi]; omega
    · rw [degree_leaf h hh w (by omega) hw]

private lemma sum_degree_sub_one_tree (h : ℕ) (hh : 1 ≤ h) :
    2 * (∑ w ∈ treeFinset h, ((ternaryTreeApex h).degree w - 1)) = 5 * 3 ^ h - 5 := by
  have hni : 1 ≤ nInternal h := by
    have h1 := repunit3_mono hh
    simpa [nInternal, repunit3] using h1
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  let S0 := Finset.univ.filter (fun w : Fin (nVerts h) => w.1 = 0)
  let S1 := Finset.univ.filter (fun w : Fin (nVerts h) => 1 ≤ w.1 ∧ w.1 < nInternal h)
  let S2 := Finset.univ.filter (fun w : Fin (nVerts h) => nInternal h ≤ w.1 ∧ w.1 < nTree h)
  have hpart : treeFinset h = S0 ∪ S1 ∪ S2 := by
    ext w; simp only [treeFinset, S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; omega
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro w hw0 hw1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw0 hw1; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro w hw01 hw2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw01 hw2
    omega
  rw [hpart, Finset.sum_union hd012, Finset.sum_union hd01]
  have hsum0 : ∑ w ∈ S0, ((ternaryTreeApex h).degree w - 1) = 2 := by
    have hS0 : S0 = {⟨0, by simp [nVerts]⟩} := by
      ext w; simp [S0, Fin.ext_iff]
    rw [hS0, Finset.sum_singleton, degree_root h hh]
  have hsum1 : ∑ w ∈ S1, ((ternaryTreeApex h).degree w - 1) = 3 * (nInternal h - 1) := by
    have hcongr : ∑ w ∈ S1, ((ternaryTreeApex h).degree w - 1) = ∑ _w ∈ S1, 3 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [degree_internal h w hw.1 hw.2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hcard : S1.card = (Finset.Ico 1 (nInternal h)).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_Ico.mpr hw
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, by simp [nVerts]; omega⟩, by simp [S1, hk.1, hk.2], rfl⟩
    rw [hcard, Nat.card_Ico]
  have hsum2 : ∑ w ∈ S2, ((ternaryTreeApex h).degree w - 1) = 3 ^ h := by
    have hcongr : ∑ w ∈ S2, ((ternaryTreeApex h).degree w - 1) = ∑ _w ∈ S2, 1 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [degree_leaf h hh w hw.1 hw.2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard : S2.card = (Finset.Ico (nInternal h) (nTree h)).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_Ico.mpr hw
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, by simp [nVerts]; omega⟩, by simp [S2, hk.1, hk.2], rfl⟩
    rw [hcard, Nat.card_Ico, nTree_sub_nInternal]
  rw [hsum0, hsum1, hsum2]
  have hrf := repunit3_formula h
  simp only [nInternal] at hni ⊢
  omega

/- ## Section 3: Level function and telescoping sum on `T_{3,h}` -/

private def levelOf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, v => if v < repunit3 (d + 1) then levelOf d v else d + 1

private lemma levelOf_le (d v : ℕ) : levelOf d v ≤ d := by
  induction d with
  | zero => simp [levelOf]
  | succ d ih =>
    simp only [levelOf]
    split_ifs
    · exact Nat.le_succ_of_le ih
    · exact le_rfl

private lemma levelOf_bounds (d v : ℕ) (hv : v < repunit3 (d + 1)) :
    repunit3 (levelOf d v) ≤ v ∧ v < repunit3 (levelOf d v + 1) := by
  induction d with
  | zero =>
    simp only [levelOf, repunit3] at hv ⊢
    omega
  | succ d ih =>
    simp only [levelOf]
    split_ifs with hlt
    · exact ih hlt
    · exact ⟨by omega, hv⟩

private lemma levelOf_eq_of_bounds {h d v : ℕ} (hd : d ≤ h)
    (h1 : repunit3 d ≤ v) (h2 : v < repunit3 (d + 1)) : levelOf h v = d := by
  have hv : v < repunit3 (h + 1) := lt_of_lt_of_le h2 (repunit3_mono (Nat.succ_le_succ hd))
  have hb := levelOf_bounds h v hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : repunit3 (levelOf h v + 1) ≤ repunit3 d := repunit3_mono (by omega)
    omega
  · have : repunit3 (d + 1) ≤ repunit3 (levelOf h v) := repunit3_mono (by omega)
    omega

private lemma levelOf_zero (h : ℕ) : levelOf h 0 = 0 :=
  levelOf_eq_of_bounds (Nat.zero_le h) (by simp [repunit3]) (by simp [repunit3])

private lemma levelOf_leaf (h v : ℕ) (h1 : nInternal h ≤ v) (h2 : v < nTree h) :
    levelOf h v = h :=
  levelOf_eq_of_bounds le_rfl h1 h2

private lemma levelOf_internal_lt (h v : ℕ) (hv : v < nInternal h) :
    levelOf h v < h := by
  have hb := levelOf_bounds h v (lt_trans hv (repunit3_strictMono (Nat.lt_succ_self h)))
  by_contra hge
  have heq : levelOf h v = h := by have := levelOf_le h v; omega
  rw [heq] at hb
  simp only [nInternal] at hv
  omega

private lemma levelOf_child (h v r : ℕ) (hv : v < nInternal h) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    levelOf h (3 * v + r) = levelOf h v + 1 := by
  have hlt : levelOf h v < h := levelOf_internal_lt h v hv
  have hb := levelOf_bounds h v (lt_trans hv (repunit3_strictMono (Nat.lt_succ_self h)))
  refine levelOf_eq_of_bounds (Nat.succ_le_of_lt hlt) ?_ ?_
  · rw [show repunit3 (levelOf h v + 1) = 3 * repunit3 (levelOf h v) + 1 from rfl]; omega
  · rw [show repunit3 (levelOf h v + 1 + 1) = 3 * repunit3 (levelOf h v + 1) + 1 from rfl]; omega

private def subWeight (h v : ℕ) : ℤ := (3 : ℤ) ^ (h - levelOf h v)

private lemma subWeight_child (h v r : ℕ) (hv : v < nInternal h) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    3 * subWeight h (3 * v + r) = subWeight h v := by
  simp only [subWeight, levelOf_child h v r hv hr1 hr3]
  have hlt := levelOf_internal_lt h v hv
  have hexp : h - levelOf h v = (h - (levelOf h v + 1)) + 1 := by omega
  rw [hexp, pow_succ, mul_comm]

private lemma sum_children_eq_range (h : ℕ) (F : ℕ → ℤ) :
    ∑ v ∈ Finset.range (nInternal h), (F (3 * v + 1) + F (3 * v + 2) + F (3 * v + 3)) =
    ∑ w ∈ Finset.Ico 1 (nTree h), F w := by
  have hnt : nTree h = 3 * nInternal h + 1 := rfl
  rw [hnt]
  generalize nInternal h = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : Finset.Ico 1 (3 * (m + 1) + 1) =
        Finset.Ico 1 (3 * m + 1) ∪ {3 * m + 1, 3 * m + 2, 3 * m + 3} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Ico 1 (3 * m + 1)) {3 * m + 1, 3 * m + 2, 3 * m + 3} := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hne1 : 3 * m + 1 ∉ ({3 * m + 2, 3 * m + 3} : Finset ℕ) := by simp
    have hne2 : 3 * m + 2 ∉ ({3 * m + 3} : Finset ℕ) := by simp
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    ring

private lemma tree_telescoping (h : ℕ) (hh : 1 ≤ h) (g : ℕ → ℤ) :
    (∑ w ∈ Finset.Ico (nInternal h) (nTree h), g w) - g 0 * (3 : ℤ) ^ h =
    ∑ v ∈ Finset.range (nInternal h),
      ((g (3 * v + 1) - g v) * subWeight h (3 * v + 1) +
       (g (3 * v + 2) - g v) * subWeight h (3 * v + 2) +
       (g (3 * v + 3) - g v) * subWeight h (3 * v + 3)) := by
  have hni : 1 ≤ nInternal h := by
    have h1 := repunit3_mono hh; simpa [nInternal, repunit3] using h1
  have hle : nInternal h ≤ nTree h := by simp [nTree, nInternal, repunit3]; omega
  have hsplit_rhs :
      ∑ v ∈ Finset.range (nInternal h),
        ((g (3 * v + 1) - g v) * subWeight h (3 * v + 1) +
         (g (3 * v + 2) - g v) * subWeight h (3 * v + 2) +
         (g (3 * v + 3) - g v) * subWeight h (3 * v + 3)) =
      (∑ v ∈ Finset.range (nInternal h),
        (g (3 * v + 1) * subWeight h (3 * v + 1) +
         g (3 * v + 2) * subWeight h (3 * v + 2) +
         g (3 * v + 3) * subWeight h (3 * v + 3))) -
      (∑ v ∈ Finset.range (nInternal h), g v * subWeight h v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_range] at hv
    have hw1 := subWeight_child h v 1 hv (by omega) (by omega)
    have hw2 := subWeight_child h v 2 hv (by omega) (by omega)
    have hw3 := subWeight_child h v 3 hv (by omega) (by omega)
    have hsum : subWeight h (3 * v + 1) + subWeight h (3 * v + 2) + subWeight h (3 * v + 3) =
        subWeight h v := by linarith
    rw [← hsum]
    ring
  rw [hsplit_rhs, sum_children_eq_range h (fun w => g w * subWeight h w)]
  have hIco1 : ∑ w ∈ Finset.Ico 1 (nTree h), g w * subWeight h w =
      (∑ w ∈ Finset.Ico 1 (nInternal h), g w * subWeight h w) +
      (∑ w ∈ Finset.Ico (nInternal h) (nTree h), g w * subWeight h w) :=
    (Finset.sum_Ico_consecutive _ hni hle).symm
  have hRange : ∑ v ∈ Finset.range (nInternal h), g v * subWeight h v =
      g 0 * subWeight h 0 + ∑ w ∈ Finset.Ico 1 (nInternal h), g w * subWeight h w := by
    rw [← Nat.Ico_zero_eq_range]
    have := (Finset.sum_Ico_consecutive (fun v => g v * subWeight h v) (Nat.zero_le 1) hni).symm
    rw [this]
    simp
  have hleaf : ∑ w ∈ Finset.Ico (nInternal h) (nTree h), g w * subWeight h w =
      ∑ w ∈ Finset.Ico (nInternal h) (nTree h), g w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_Ico] at hw
    simp [subWeight, levelOf_leaf h w hw.1 hw.2]
  have hroot : subWeight h 0 = (3 : ℤ) ^ h := by
    simp [subWeight, levelOf_zero]
  rw [hIco1, hRange, hleaf, hroot]
  ring

/-- Given a separator set `S ⊆ range (nTree h)`, a `0/1` indicator `g` that vanishes on `S` and is
constant across tree edges outside `S`, and a `0/1` leaf indicator `indK` agreeing with `g` on
leaves outside `S`, we have `h ≤ S.card` whenever the total count of `indK` on leaves equals
`repunit3 h`. -/
private lemma separator_card_ge_height (h : ℕ) (hh : 1 ≤ h)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (nTree h))
    (g indK : ℕ → ℤ)
    (hg01 : ∀ v, g v = 0 ∨ g v = 1)
    (hK01 : ∀ v, indK v = 0 ∨ indK v = 1)
    (hgS : ∀ v ∈ S, g v = 0)
    (hEdge : ∀ v < nInternal h, ∀ r, 1 ≤ r → r ≤ 3 → v ∉ S → (3 * v + r) ∉ S → g (3 * v + r) = g v)
    (hLeaf : ∀ w, nInternal h ≤ w → w < nTree h → w ∉ S → g w = indK w)
    (hCount : ∑ w ∈ Finset.Ico (nInternal h) (nTree h), indK w = (repunit3 h : ℤ)) :
    h ≤ S.card := by
  have hni : 1 ≤ nInternal h := by
    have h1 := repunit3_mono hh; simpa [nInternal, repunit3] using h1
  have hle : nInternal h ≤ nTree h := by simp [nTree, nInternal, repunit3]; omega
  -- Define per-vertex contribution `delta s` for each `s < nTree h`
  let delta : ℕ → ℤ := fun s =>
    if s ∈ S then
      if s < nInternal h then
        (if s = 0 then 0 else -g ((s - 1) / 3) * subWeight h s) +
        (g (3 * s + 1) * subWeight h (3 * s + 1) +
         g (3 * s + 2) * subWeight h (3 * s + 2) +
         g (3 * s + 3) * subWeight h (3 * s + 3))
      else
        indK s - g ((s - 1) / 3)
    else 0
  -- Step 1: Prove `∑ s ∈ S, delta s = repunit3 h - g 0 * 3^h`
  have hsum_delta : ∑ s ∈ S, delta s = (repunit3 h : ℤ) - g 0 * (3 : ℤ) ^ h := by
    have hsum_range : ∑ s ∈ S, delta s = ∑ s ∈ Finset.range (nTree h), delta s := by
      refine Finset.sum_subset hS fun s _ hs => ?_
      simp [delta, hs]
    rw [hsum_range, ← hCount]
    -- Rewrite LHS by telescoping
    have htel := tree_telescoping h hh g
    -- On leaves: `indK w - g w = if w ∈ S then indK w else 0`
    have hleaf_diff :
        (∑ w ∈ Finset.Ico (nInternal h) (nTree h), indK w) -
        (∑ w ∈ Finset.Ico (nInternal h) (nTree h), g w) =
        ∑ w ∈ Finset.Ico (nInternal h) (nTree h), (if w ∈ S then indK w else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.mem_Ico] at hw
      by_cases hwS : w ∈ S
      · simp [hwS, hgS w hwS]
      · simp [hwS, hLeaf w hw.1 hw.2 hwS]
    -- On every edge (v, 3*v+r):
    -- `(g c - g v) * L c = (if v ∈ S then g c * L c else 0) - (if c ∈ S then g v * L c else 0)`
    have hedge_id : ∀ v < nInternal h, ∀ r, 1 ≤ r → r ≤ 3 →
        (g (3 * v + r) - g v) * subWeight h (3 * v + r) =
        (if v ∈ S then g (3 * v + r) * subWeight h (3 * v + r) else 0) -
        (if (3 * v + r) ∈ S then g v * subWeight h (3 * v + r) else 0) := by
      intro v hv r hr1 hr3
      by_cases hvS : v ∈ S <;> by_cases hcS : (3 * v + r) ∈ S
      · simp [hvS, hcS, hgS v hvS, hgS (3 * v + r) hcS]
      · simp [hvS, hcS, hgS v hvS]
      · simp [hvS, hcS, hgS (3 * v + r) hcS]
      · simp [hvS, hcS, hEdge v hv r hr1 hr3 hvS hcS]
    -- Combine into range (nTree h)
    have hchild_neg :
        ∑ v ∈ Finset.range (nInternal h),
          ((if (3 * v + 1) ∈ S then g v * subWeight h (3 * v + 1) else 0) +
           (if (3 * v + 2) ∈ S then g v * subWeight h (3 * v + 2) else 0) +
           (if (3 * v + 3) ∈ S then g v * subWeight h (3 * v + 3) else 0)) =
        ∑ w ∈ Finset.Ico 1 (nTree h), (if w ∈ S then g ((w - 1) / 3) * subWeight h w else 0) := by
      rw [← sum_children_eq_range h (fun w => if w ∈ S then g ((w - 1) / 3) * subWeight h w else 0)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : (3 * v + 1 - 1) / 3 = v := by omega
      have h2 : (3 * v + 2 - 1) / 3 = v := by omega
      have h3 : (3 * v + 3 - 1) / 3 = v := by omega
      rw [h1, h2, h3]
    -- Split `∑ s ∈ range (nTree h), delta s` into `{0}`, `Ico 1 (nInternal h)`, `Ico (nInternal h) (nTree h)`
    have hsplit_delta :
        ∑ s ∈ Finset.range (nTree h), delta s =
        (∑ v ∈ Finset.range (nInternal h),
          if v ∈ S then
            g (3 * v + 1) * subWeight h (3 * v + 1) +
            g (3 * v + 2) * subWeight h (3 * v + 2) +
            g (3 * v + 3) * subWeight h (3 * v + 3)
          else 0) -
        (∑ w ∈ Finset.Ico 1 (nTree h),
          if w ∈ S then g ((w - 1) / 3) * subWeight h w else 0) +
        (∑ w ∈ Finset.Ico (nInternal h) (nTree h),
          if w ∈ S then indK w else 0) := by
      have hsplit_main :
          ∑ s ∈ Finset.range (nTree h), delta s =
          (∑ s ∈ Finset.range (nInternal h), delta s) +
          (∑ s ∈ Finset.Ico (nInternal h) (nTree h), delta s) := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact (Finset.sum_Ico_consecutive delta (Nat.zero_le _) hle).symm
      have hpart_int :
          ∑ s ∈ Finset.range (nInternal h), delta s =
          (∑ s ∈ Finset.range (nInternal h),
            if s ∈ S then
              g (3 * s + 1) * subWeight h (3 * s + 1) +
              g (3 * s + 2) * subWeight h (3 * s + 2) +
              g (3 * s + 3) * subWeight h (3 * s + 3)
            else 0) -
          (∑ s ∈ Finset.Ico 1 (nInternal h),
            if s ∈ S then g ((s - 1) / 3) * subWeight h s else 0) := by
        have hI1 : ∑ s ∈ Finset.range (nInternal h),
            (if s ∈ S then (if s = 0 then (0 : ℤ) else g ((s - 1) / 3) * subWeight h s) else 0) =
            ∑ s ∈ Finset.Ico 1 (nInternal h),
              if s ∈ S then g ((s - 1) / 3) * subWeight h s else 0 := by
          rw [← Nat.Ico_zero_eq_range,
              ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hni]
          simp only [Finset.sum_Ico_succ_top (Nat.zero_le 0), Finset.Ico_self, Finset.sum_empty,
            zero_add, ↓reduceIte, ite_self]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_Ico] at hs
          have hs0 : s ≠ 0 := by omega
          simp [hs0]
        rw [← hI1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_range] at hs
        by_cases hsS : s ∈ S
        · by_cases hs0 : s = 0
          · subst hs0; simp [delta, hs, hsS]
          · simp [delta, hs, hsS, hs0]; ring
        · simp [delta, hsS]
      have hpart_leaf :
          ∑ s ∈ Finset.Ico (nInternal h) (nTree h), delta s =
          (∑ w ∈ Finset.Ico (nInternal h) (nTree h), if w ∈ S then indK w else 0) -
          (∑ w ∈ Finset.Ico (nInternal h) (nTree h),
            if w ∈ S then g ((w - 1) / 3) * subWeight h w else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.mem_Ico] at hw
        have hnot : ¬ (w < nInternal h) := by omega
        have hsw : subWeight h w = 1 := by simp [subWeight, levelOf_leaf h w hw.1 hw.2]
        by_cases hwS : w ∈ S <;> simp [delta, hnot, hwS, hsw]
      have hIco_neg :
          ∑ w ∈ Finset.Ico 1 (nTree h), (if w ∈ S then g ((w - 1) / 3) * subWeight h w else 0) =
          (∑ w ∈ Finset.Ico 1 (nInternal h), if w ∈ S then g ((w - 1) / 3) * subWeight h w else 0) +
          (∑ w ∈ Finset.Ico (nInternal h) (nTree h),
            if w ∈ S then g ((w - 1) / 3) * subWeight h w else 0) :=
        (Finset.sum_Ico_consecutive _ hni hle).symm
      rw [hsplit_main, hpart_int, hpart_leaf, hIco_neg]
      ring
    -- Put everything together!
    have htel2 :
        ∑ v ∈ Finset.range (nInternal h),
          ((g (3 * v + 1) - g v) * subWeight h (3 * v + 1) +
           (g (3 * v + 2) - g v) * subWeight h (3 * v + 2) +
           (g (3 * v + 3) - g v) * subWeight h (3 * v + 3)) =
        (∑ v ∈ Finset.range (nInternal h),
          if v ∈ S then
            g (3 * v + 1) * subWeight h (3 * v + 1) +
            g (3 * v + 2) * subWeight h (3 * v + 2) +
            g (3 * v + 3) * subWeight h (3 * v + 3)
          else 0) -
        (∑ w ∈ Finset.Ico 1 (nTree h),
          if w ∈ S then g ((w - 1) / 3) * subWeight h w else 0) := by
      rw [← hchild_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_range] at hv
      rw [hedge_id v hv 1 (by omega) (by omega),
          hedge_id v hv 2 (by omega) (by omega),
          hedge_id v hv 3 (by omega) (by omega)]
      by_cases hvS : v ∈ S <;> simp [hvS] <;> ring
    rw [hsplit_delta]
    linarith
  -- Step 2: Each `delta s` for `s ∈ S` is a single signed ternary term `(d, e)` with `-2 ≤ d ≤ 2`
  have hterm : ∀ s ∈ S, ∃ p : ℤ × ℕ, (-2 ≤ p.1 ∧ p.1 ≤ 2) ∧ p.1 * (3 : ℤ) ^ p.2 = delta s := by
    intro s hs
    have hs_lt : s < nTree h := Finset.mem_range.mp (hS hs)
    by_cases hsi : s < nInternal h
    · have hlt := levelOf_internal_lt h s hsi
      let e := h - (levelOf h s + 1)
      have hw1 : subWeight h (3 * s + 1) = (3 : ℤ) ^ e := by
        simp [subWeight, levelOf_child h s 1 hsi (by omega) (by omega), e]
      have hw2 : subWeight h (3 * s + 2) = (3 : ℤ) ^ e := by
        simp [subWeight, levelOf_child h s 2 hsi (by omega) (by omega), e]
      have hw3 : subWeight h (3 * s + 3) = (3 : ℤ) ^ e := by
        simp [subWeight, levelOf_child h s 3 hsi (by omega) (by omega), e]
      have hws : subWeight h s = 3 * (3 : ℤ) ^ e := by
        have := subWeight_child h s 1 hsi (by omega) (by omega)
        rw [hw1] at this; exact this.symm
      let c : ℤ := (g (3 * s + 1) + g (3 * s + 2) + g (3 * s + 3)) -
        (if s = 0 then 0 else 3 * g ((s - 1) / 3))
      have hdelta_eq : delta s = c * (3 : ℤ) ^ e := by
        simp only [delta, hs, hsi, ↓reduceIte, hw1, hw2, hw3, hws, c]
        split_ifs <;> ring
      have hc1 := hg01 (3 * s + 1)
      have hc2 := hg01 (3 * s + 2)
      have hc3 := hg01 (3 * s + 3)
      have hcp := hg01 ((s - 1) / 3)
      have hc_bound : -3 ≤ c ∧ c ≤ 3 := by
        dsimp only [c]; split_ifs <;> omega
      by_cases hc3p : c = 3
      · refine ⟨(1, e + 1), by omega, ?_⟩
        rw [hdelta_eq, hc3p, pow_succ]; ring
      · by_cases hc3m : c = -3
        · refine ⟨(-1, e + 1), by omega, ?_⟩
          rw [hdelta_eq, hc3m, pow_succ]; ring
        · exact ⟨(c, e), by omega, hdelta_eq.symm⟩
    · have hK := hK01 s
      have hp := hg01 ((s - 1) / 3)
      refine ⟨(indK s - g ((s - 1) / 3), 0), by omega, ?_⟩
      simp [delta, hs, hsi]
  -- Step 3: Build the list `L` of length `S.card` and apply `ternary_weight_lower_bound`
  classical
  let termOf : ℕ → ℤ × ℕ := fun s =>
    if hs : s ∈ S then Classical.choose (hterm s hs) else (0, 0)
  let L : List (ℤ × ℕ) := S.toList.map termOf
  have hL_valid : ValidDigits L := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
    have hsS : s ∈ S := Finset.mem_toList.mp hs
    simp only [termOf, hsS, ↓reduceDIte]
    exact (Classical.choose_spec (hterm s hsS)).1
  have hL_eval : evalTernary L = (repunit3 h : ℤ) - g 0 * (3 : ℤ) ^ h := by
    rw [← hsum_delta]
    simp only [evalTernary, L, List.map_map]
    have hlist : (S.toList.map delta).sum = ∑ s ∈ S, delta s := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [← hlist]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hsS : s ∈ S := Finset.mem_toList.mp hs
    simp only [Function.comp_apply, termOf, hsS, ↓reduceDIte]
    exact (Classical.choose_spec (hterm s hsS)).2
  have hL_target : IsTarget h (evalTernary L) := by
    rw [hL_eval]
    rcases hg01 0 with h0 | h0
    · rw [h0]; simp [IsTarget]
    · rw [h0, one_mul]
      have hr : (2 : ℤ) * (repunit3 h : ℤ) + 1 = (3 : ℤ) ^ h := by
        exact_mod_cast repunit3_formula h
      have heq : (repunit3 h : ℤ) - (3 : ℤ) ^ h = -((repunit3 h : ℤ) + 1) := by omega
      rw [heq]; exact Or.inr (Or.inr (Or.inr rfl))
  have hlen := ternary_weight_lower_bound h hh L hL_valid hL_target
  simpa [L, Finset.length_toList] using hlen

/- ## Section 4: Cyclic interval cut lemma, double counting, and main disproof -/

private lemma mod_succ_inArc_iff {t p q x : ℕ} (hpq : p < q) (hqt : q < t) (hxt : x < t)
    (hxp : x ≠ p) (hxq : x ≠ q) :
    (p < x ∧ x ≤ q) ↔ (p < (x + 1) % t ∧ (x + 1) % t ≤ q) := by
  by_cases hlt : x + 1 < t
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hxeq : x + 1 = t := by omega
    rw [hxeq, Nat.mod_self]; omega

private lemma cyclic_interval_constant_on_arc {t st ln p q : ℕ} (ht : 1 ≤ t)
    (hpq : p < q) (hqt : q < t)
    (hp : p ∉ (Finset.range (ln - 1)).image (fun j => (st + j) % t))
    (hq : q ∉ (Finset.range (ln - 1)).image (fun j => (st + j) % t))
    {j₁ j₂ : ℕ} (hj₁ : j₁ < ln) (hj₂ : j₂ < ln) :
    (p < (st + j₁) % t ∧ (st + j₁) % t ≤ q) ↔ (p < (st + j₂) % t ∧ (st + j₂) % t ≤ q) := by
  suffices hstep : ∀ a d : ℕ, a + d < ln →
      ((p < (st + a) % t ∧ (st + a) % t ≤ q) ↔ (p < (st + (a + d)) % t ∧ (st + (a + d)) % t ≤ q)) by
    rcases le_total j₁ j₂ with hle | hle
    · have := hstep j₁ (j₂ - j₁) (by omega)
      rwa [Nat.add_sub_cancel' hle] at this
    · have := hstep j₂ (j₁ - j₂) (by omega)
      rw [Nat.add_sub_cancel' hle] at this
      exact this.symm
  intro a d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro had
    rw [ih (by omega)]
    have hlt_m1 : a + d < ln - 1 := by omega
    set x := (st + (a + d)) % t
    have hxt : x < t := Nat.mod_lt _ (by omega)
    have hx_mem : x ∈ (Finset.range (ln - 1)).image (fun j => (st + j) % t) :=
      Finset.mem_image.mpr ⟨a + d, Finset.mem_range.mpr hlt_m1, rfl⟩
    have hxp : x ≠ p := fun h => hp (h ▸ hx_mem)
    have hxq : x ≠ q := fun h => hq (h ▸ hx_mem)
    have hmod : (st + (a + (d + 1))) % t = (x + 1) % t := by
      have : st + (a + (d + 1)) = (st + (a + d)) + 1 := by omega
      rw [this, Nat.add_mod]
      conv_rhs => rw [Nat.add_mod]
      simp [x]
    rw [hmod]
    exact mod_succ_inArc_iff hpq hqt hxt hxp hxq

private lemma degree_le_len {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : Sym2 (Fin n) → Fin t} (hα : IsProperEdgeColoring G α)
    {start len : Fin n → ℕ}
    (hcov : ∀ v u : Fin n, G.Adj v u → ∃ j < len v, (α s(v, u)).1 = (start v + j) % t)
    (v : Fin n) : G.degree v ≤ len v := by
  let S := (Finset.range (len v)).image (fun j => (start v + j) % t)
  have hcard : (G.neighborFinset v).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun u => (α s(v, u)).1) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨j, hj, hjeq⟩ := hcov v u hu
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, hjeq.symm⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
      by_contra hne
      have hdiff := hα v u₁ u₂ hu₁ hu₂ hne
      exact hdiff (Fin.ext heq)
  have hS : S.card ≤ len v := (Finset.card_image_le).trans (by simp)
  exact hcard.trans hS

/-- Lower bound for every height `h ≥ 1`: `2 * def_c(ternaryTreeApex h) ≥ (h - 5) * 3^h + 5`,
stated without subtraction as `h * 3^h + 5 ≤ 2 * d + 5 * 3^h` for any `d ≥ def_c`. -/
theorem cyclic_deficiency_ternaryTreeApex_ge (h : ℕ) (hh : 1 ≤ h) (d : ℕ)
    (hd : CyclicDeficiencyLe (ternaryTreeApex h) d) : h * 3 ^ h + 5 ≤ 2 * d + 5 * 3 ^ h := by
  classical
  have hh1 : 1 ≤ h := hh
  obtain ⟨t, ht, α, hα, start, len, _hlen_le, hcov, hdef_le⟩ := hd
  let G := ternaryTreeApex h
  let D := 3 ^ h
  let a := repunit3 h
  have ha_lt : a < D := by
    have := repunit3_formula h
    simp only [a, D]; omega
  let apex : Fin (nVerts h) := ⟨nTree h, by simp [nVerts]⟩
  -- Map `Fin D` to the `D` leaves in `Fin (nVerts h)`
  let leafFin : Fin D → Fin (nVerts h) := fun idx =>
    ⟨nInternal h + idx.1, by
      have := nTree_sub_nInternal h
      simp only [nVerts, D] at idx ⊢; omega⟩
  have hleaf_adj : ∀ idx : Fin D, G.Adj apex (leafFin idx) := by
    intro idx
    refine (ternaryTreeApex_adj h _ _).mpr ?_
    right; right; right
    have := nTree_sub_nInternal h
    refine ⟨by simp [leafFin], ?_, rfl⟩
    simp only [leafFin, D] at idx ⊢; omega
  -- Leaf colors are `D` distinct elements of `Fin t`
  let leafCol : Fin D → Fin t := fun idx => α s(apex, leafFin idx)
  have hleafCol_inj : Function.Injective leafCol := by
    intro i₁ i₂ heq
    by_contra hne
    have hvf : leafFin i₁ ≠ leafFin i₂ := by
      intro hfeq
      apply hne; apply Fin.ext
      have := congrArg Fin.val hfeq
      simp only [leafFin] at this; omega
    exact hα apex (leafFin i₁) (leafFin i₂) (hleaf_adj i₁) (hleaf_adj i₂) hvf heq
  let C : Finset (Fin t) := Finset.univ.image leafCol
  have hC_card : C.card = D := by
    rw [Finset.card_image_of_injective _ hleafCol_inj, Finset.card_univ, Fintype.card_fin]
  let cEmb : Fin D ↪o Fin t := C.orderEmbOfFin hC_card
  let c : Fin D → ℕ := fun i => (cEmb i).1
  have hc_lt : ∀ i : Fin D, c i < t := fun i => (cEmb i).2
  have hc_strict : StrictMono c := fun i j hij => cEmb.strictMono hij
  have hc_inj : Function.Injective c := hc_strict.injective
  -- Every tree vertex `w < nTree h` has `2 ≤ degree w ≤ len w`
  have hdeg_le : ∀ v : Fin (nVerts h), G.degree v ≤ len v := degree_le_len G hα hcov
  -- Define covered cycle-edges `E w` for each `w : Fin (nVerts h)`
  let E : Fin (nVerts h) → Finset ℕ := fun w =>
    (Finset.range (len w - 1)).image (fun j => (start w + j) % t)
  have hE_card : ∀ w : Fin (nVerts h), (E w).card ≤ len w - 1 := fun w =>
    (Finset.card_image_le).trans (by simp)
  -- For any `i : Fin D`, let `j = (i + a) % D`, and show `h ≤ |{w ∈ treeFinset h : c i ∈ E w ∨ c j ∈ E w}|`
  let shift : Fin D → Fin D := fun i => ⟨(i.1 + a) % D, Nat.mod_lt _ (by positivity)⟩
  have hcut : ∀ i : Fin D,
      h ≤ (treeFinset h |>.filter (fun w => c i ∈ E w ∨ c (shift i) ∈ E w)).card := by
    intro i
    let j := shift i
    let Sfin : Finset (Fin (nVerts h)) :=
      (treeFinset h).filter (fun w => c i ∈ E w ∨ c j ∈ E w)
    let S : Finset ℕ := Sfin.image Fin.val
    have hScard : S.card = Sfin.card :=
      Finset.card_image_of_injective _ Fin.val_injective
    have hSsub : S ⊆ Finset.range (nTree h) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      rw [Finset.mem_filter] at hw
      simp only [treeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_range.mpr hw.1
    -- Define `p < q < t` and predicate `P : ℕ → Prop` on colors
    let p : ℕ := if i.1 + a < D then c i else c j
    let q : ℕ := if i.1 + a < D then c j else c i
    have hpq : p < q := by
      dsimp only [p, q]
      split_ifs with hlt
      · apply hc_strict
        change i.1 < (i.1 + a) % D
        rw [Nat.mod_eq_of_lt hlt]
        have ha_pos : 1 ≤ a := by
          have := repunit3_mono hh1; simpa [a, repunit3] using this
        omega
      · apply hc_strict
        change (i.1 + a) % D < i.1
        have hmod : (i.1 + a) % D = i.1 + a - D := by
          have hsub : i.1 + a = D + (i.1 + a - D) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
    have hqt : q < t := by
      dsimp only [q]; split_ifs <;> exact hc_lt _
    let inK : ℕ → Prop := fun x =>
      if i.1 + a < D then (p < x ∧ x ≤ q) else ¬ (p < x ∧ x ≤ q)
    -- Show `p ∈ E w ∨ q ∈ E w ↔ c i ∈ E w ∨ c j ∈ E w`
    have hpq_mem : ∀ w, (p ∈ E w ∨ q ∈ E w) ↔ (c i ∈ E w ∨ c j ∈ E w) := by
      intro w; dsimp only [p, q]; split_ifs <;> tauto
    -- Define `g : ℕ → ℤ` and `indK : ℕ → ℤ`
    let g : ℕ → ℤ := fun v =>
      if hv : v < nTree h then
        if v ∈ S then 0
        else
          let w : Fin (nVerts h) := ⟨v, by simp [nVerts]; omega⟩
          if inK ((start w) % t) then 1 else 0
      else 0
    let indK : ℕ → ℤ := fun v =>
      if hv : nInternal h ≤ v ∧ v < nTree h then
        let w : Fin (nVerts h) := ⟨v, by simp [nVerts]; omega⟩
        if inK (α s(apex, w)).1 then 1 else 0
      else 0
    -- Key invariance: for `w ∈ treeFinset h`, if `w.1 ∉ S`, then every incident edge color at `w`
    -- satisfies `inK (α s(w, u)).1 ↔ inK ((start w) % t)`
    have hconst : ∀ (w u : Fin (nVerts h)), w ∈ treeFinset h → w.1 ∉ S → G.Adj w u →
        (inK (α s(w, u)).1 ↔ inK ((start w) % t)) := by
      intro w u hw hwS hadj
      have hnotSfin : w ∉ Sfin := fun h => hwS (Finset.mem_image.mpr ⟨w, h, rfl⟩)
      have hnotpq : ¬ (p ∈ E w ∨ q ∈ E w) := by
        rw [hpq_mem]
        intro hmem
        exact hnotSfin (Finset.mem_filter.mpr ⟨hw, hmem⟩)
      have hp_not : p ∉ E w := fun h => hnotpq (Or.inl h)
      have hq_not : q ∉ E w := fun h => hnotpq (Or.inr h)
      obtain ⟨j_u, hj_u, hjeq⟩ := hcov w u hadj
      have hlen_pos : 0 < len w := by
        have h2 := degree_tree_ge_two h hh1 w hw
        have h3 := hdeg_le w
        omega
      have hiff := cyclic_interval_constant_on_arc ht hpq hqt hp_not hq_not hj_u hlen_pos
      rw [← hjeq, add_zero] at hiff
      dsimp only [inK]
      split_ifs
      · exact hiff
      · exact not_congr hiff
    -- Verify the hypotheses of `separator_card_ge_height`
    have hg01 : ∀ v, g v = 0 ∨ g v = 1 := by
      intro v; dsimp only [g]; split_ifs <;> simp
    have hK01 : ∀ v, indK v = 0 ∨ indK v = 1 := by
      intro v; dsimp only [indK]; split_ifs <;> simp
    have hgS : ∀ v ∈ S, g v = 0 := by
      intro v hv; dsimp only [g]; split_ifs <;> simp_all
    have hEdge : ∀ v < nInternal h, ∀ r, 1 ≤ r → r ≤ 3 → v ∉ S → (3 * v + r) ∉ S →
        g (3 * v + r) = g v := by
      intro v hv r hr1 hr3 hvS hcS
      have hnt : nTree h = 3 * nInternal h + 1 := rfl
      have hvt : v < nTree h := by omega
      have hct : 3 * v + r < nTree h := by omega
      let wv : Fin (nVerts h) := ⟨v, by simp [nVerts]; omega⟩
      let wc : Fin (nVerts h) := ⟨3 * v + r, by simp [nVerts]; omega⟩
      have hwv : wv ∈ treeFinset h := by simp [treeFinset, wv, hvt]
      have hwc : wc ∈ treeFinset h := by simp [treeFinset, wc, hct]
      have hadj : G.Adj wv wc := by
        refine (ternaryTreeApex_adj h _ _).mpr ?_; left; refine ⟨hv, ?_⟩; dsimp only [wv, wc]; omega
      have h1 := hconst wv wc hwv hvS hadj
      have h2 := hconst wc wv hwc hcS hadj.symm
      rw [Sym2.eq_swap] at h2
      have heqv : inK ((start wc) % t) ↔ inK ((start wv) % t) := h2.symm.trans h1
      simp only [g, hvt, hct, hvS, hcS, ↓reduceDIte, ↓reduceIte]
      by_cases hcond : inK ((start wv) % t)
      · have hcond' : inK ((start wc) % t) := heqv.mpr hcond
        simp [wv, wc, hcond, hcond']
      · have hcond' : ¬ inK ((start wc) % t) := fun h => hcond (heqv.mp h)
        simp [wv, wc, hcond, hcond']
    have hLeaf : ∀ v, nInternal h ≤ v → v < nTree h → v ∉ S → g v = indK v := by
      intro v hv1 hv2 hvS
      let w : Fin (nVerts h) := ⟨v, by simp [nVerts]; omega⟩
      have hw : w ∈ treeFinset h := by simp [treeFinset, w, hv2]
      have hadj : G.Adj w apex := by
        refine (ternaryTreeApex_adj h _ _).mpr ?_; right; right; left; exact ⟨hv1, hv2, rfl⟩
      have h1 := hconst w apex hw hvS hadj
      rw [Sym2.eq_swap] at h1
      simp only [g, indK, hv1, hv2, hvS, and_self, ↓reduceDIte, ↓reduceIte]
      by_cases hcond : inK (α s(apex, w)).1
      · have hcond' : inK ((start w) % t) := h1.mp hcond
        simp [w, hcond, hcond']
      · have hcond' : ¬ inK ((start w) % t) := fun h => hcond (h1.mpr h)
        simp [w, hcond, hcond']
    -- Count leaves with `inK (α s(apex, w)).1` = `a`
    have hCount : ∑ w ∈ Finset.Ico (nInternal h) (nTree h), indK w = (a : ℤ) := by
      -- Map `Fin D` bijectively to `Ico (nInternal h) (nTree h)` via `idx ↦ nInternal h + idx.1`
      have hbij : ∑ w ∈ Finset.Ico (nInternal h) (nTree h), indK w =
          ∑ idx : Fin D, (if inK (leafCol idx).1 then (1 : ℤ) else 0) := by
        symm
        refine Finset.sum_bij (fun idx _ => nInternal h + idx.1) ?_ ?_ ?_ ?_
        · intro idx _
          have := nTree_sub_nInternal h
          rw [Finset.mem_Ico]; simp only [D] at idx ⊢; omega
        · intro i₁ _ i₂ _ heq; apply Fin.ext; omega
        · intro w hw
          rw [Finset.mem_Ico] at hw
          have hsub := nTree_sub_nInternal h
          refine ⟨⟨w - nInternal h, by dsimp only [D]; omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro idx _
          have := nTree_sub_nInternal h
          have h1 : nInternal h ≤ nInternal h + idx.1 := by omega
          have h2 : nInternal h + idx.1 < nTree h := by simp only [D] at idx ⊢; omega
          simp only [indK, h1, h2, and_self, ↓reduceDIte, leafCol, leafFin]
      rw [hbij]
      -- Reindex by `cEmb : Fin D ↪o Fin t` (since `C = image leafCol = range cEmb`)
      have hreidx :
          ∑ idx : Fin D, (if inK (leafCol idx).1 then (1 : ℤ) else 0) =
          ∑ k : Fin D, (if inK (c k) then (1 : ℤ) else 0) := by
        have h1 : ∑ idx : Fin D, (if inK (leafCol idx).1 then (1 : ℤ) else 0) =
            ∑ x ∈ C, (if inK x.1 then (1 : ℤ) else 0) := by
          dsimp only [C]
          exact (Finset.sum_image (f := fun x : Fin t => if inK x.1 then (1 : ℤ) else 0)
            (fun x _ y _ hxy => hleafCol_inj hxy)).symm
        have h2 : ∑ k : Fin D, (if inK (c k) then (1 : ℤ) else 0) =
            ∑ x ∈ C, (if inK x.1 then (1 : ℤ) else 0) := by
          have hrange : Finset.univ.image cEmb = C := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, cEmb]
            exact Finset.range_orderEmbOfFin C hC_card |> fun hr => by
              have : (∃ k, C.orderEmbOfFin hC_card k = x) ↔ x ∈ Set.range (C.orderEmbOfFin hC_card) := Iff.rfl
              rw [this, hr]; rfl
          rw [← hrange, Finset.sum_image (f := fun x : Fin t => if inK x.1 then (1 : ℤ) else 0)
            (fun x _ y _ hxy => cEmb.injective hxy)]
        rw [h1, h2]
      rw [hreidx]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      -- Count `{k : Fin D | inK (c k)}`
      by_cases hlt : i.1 + a < D
      · have hfilt : (Finset.univ.filter (fun k : Fin D => inK (c k))).card =
            (Finset.Ioc i.1 (i.1 + a)).card := by
          refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, inK, p, q, hlt, ↓reduceIte] at hk
            rw [Finset.mem_Ioc]
            have h1 : i < k := hc_strict.lt_iff_lt.mp hk.1
            have h2 : k ≤ j := hc_strict.le_iff_le.mp hk.2
            have hjval : j.1 = i.1 + a := Nat.mod_eq_of_lt hlt
            exact ⟨h1, by omega⟩
          · intro k₁ _ k₂ _ heq; exact Fin.ext heq
          · intro m hm
            rw [Finset.mem_Ioc] at hm
            refine ⟨⟨m, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, inK, p, q, hlt, ↓reduceIte]
            have hjval : j.1 = i.1 + a := Nat.mod_eq_of_lt hlt
            exact ⟨hc_strict (show i < ⟨m, by omega⟩ from hm.1),
                   hc_strict.monotone (show (⟨m, by omega⟩ : Fin D) ≤ j by change m ≤ j.1; omega)⟩
        rw [hfilt, Nat.card_Ioc]; omega
      · have hjval : j.1 = i.1 + a - D := by
          have hsub : i.1 + a = D + (i.1 + a - D) := by omega
          change (i.1 + a) % D = i.1 + a - D
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hcomp : Finset.univ.filter (fun k : Fin D => ¬ inK (c k)) =
            Finset.univ.filter (fun k : Fin D => j.1 < k.1 ∧ k.1 ≤ i.1) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, inK, p, q, hlt, ↓reduceIte,
            not_not]
          exact ⟨fun ⟨h1, h2⟩ => ⟨hc_strict.lt_iff_lt.mp h1, hc_strict.le_iff_le.mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨hc_strict h1, hc_strict.monotone h2⟩⟩
        have hcard_not : (Finset.univ.filter (fun k : Fin D => ¬ inK (c k))).card = i.1 - j.1 := by
          rw [hcomp]
          have hbij2 : (Finset.univ.filter (fun k : Fin D => j.1 < k.1 ∧ k.1 ≤ i.1)).card =
              (Finset.Ioc j.1 i.1).card := by
            refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Finset.mem_Ioc.mpr hk
            · intro k₁ _ k₂ _ heq; exact Fin.ext heq
            · intro m hm; rw [Finset.mem_Ioc] at hm
              exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm, rfl⟩
          rw [hbij2, Nat.card_Ioc]
        have hsum_cards :
            (Finset.univ.filter (fun k : Fin D => inK (c k))).card +
            (Finset.univ.filter (fun k : Fin D => ¬ inK (c k))).card = D := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
          have hunion : Finset.univ.filter (fun k : Fin D => inK (c k)) ∪
              Finset.univ.filter (fun k : Fin D => ¬ inK (c k)) = Finset.univ := by
            ext k; simp [em]
          rw [hunion, Finset.card_univ, Fintype.card_fin]
        omega
    rw [← hScard]
    exact separator_card_ge_height h hh1 S hSsub g indK hg01 hK01 hgS hEdge hLeaf hCount
  -- Double counting: sum `hcut i` over all `i : Fin D`
  let N : Fin D → ℕ := fun i => (treeFinset h |>.filter (fun w => c i ∈ E w)).card
  have hcut_le : ∀ i : Fin D, h ≤ N i + N (shift i) := by
    intro i
    calc h
      _ ≤ ((treeFinset h).filter (fun w => c i ∈ E w ∨ c (shift i) ∈ E w)).card := hcut i
      _ = (((treeFinset h).filter (fun w => c i ∈ E w)) ∪
           ((treeFinset h).filter (fun w => c (shift i) ∈ E w))).card := by
            congr 1; ext w; simp [Finset.mem_union, Finset.mem_filter]; tauto
      _ ≤ N i + N (shift i) := Finset.card_union_le _ _
  have hshift_bij : Function.Bijective shift := by
    refine ⟨?_, ?_⟩
    · intro i₁ i₂ heq
      have h1 : (i₁.1 + a) % D = (i₂.1 + a) % D := congrArg Fin.val heq
      apply Fin.ext
      by_cases hlt1 : i₁.1 + a < D <;> by_cases hlt2 : i₂.1 + a < D
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have hm2 : (i₂.1 + a) % D = i₂.1 + a - D := by
          have hsub : i₂.1 + a = D + (i₂.1 + a - D) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hlt1, hm2] at h1; omega
      · have hm1 : (i₁.1 + a) % D = i₁.1 + a - D := by
          have hsub : i₁.1 + a = D + (i₁.1 + a - D) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have hm1 : (i₁.1 + a) % D = i₁.1 + a - D := by
          have hsub : i₁.1 + a = D + (i₁.1 + a - D) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hm2 : (i₂.1 + a) % D = i₂.1 + a - D := by
          have hsub : i₂.1 + a = D + (i₂.1 + a - D) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at h1; omega
    · intro j
      let i_val := (j.1 + D - a) % D
      refine ⟨⟨i_val, Nat.mod_lt _ (by positivity)⟩, ?_⟩
      apply Fin.ext
      change (i_val + a) % D = j.1
      dsimp only [i_val]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : j.1 + D - a + a = j.1 + D := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hsum_shift : ∑ i : Fin D, N (shift i) = ∑ i : Fin D, N i :=
    Fintype.sum_bijective shift hshift_bij _ _ (fun _ => rfl)
  have hsum_N_lb : h * D ≤ 2 * ∑ i : Fin D, N i := by
    have h1 : ∑ _i : Fin D, h ≤ ∑ i : Fin D, (N i + N (shift i)) :=
      Finset.sum_le_sum fun i _ => hcut_le i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
        Finset.sum_add_distrib, hsum_shift, ← two_mul] at h1
    exact h1
  -- Swap the double sum: `∑ i, N i ≤ ∑ w ∈ treeFinset h, (len w - 1)`
  have hsum_N_ub : ∑ i : Fin D, N i ≤ ∑ w ∈ treeFinset h, (len w - 1) := by
    have hswap : ∑ i : Fin D, N i =
        ∑ w ∈ treeFinset h, (Finset.univ.filter (fun i : Fin D => c i ∈ E w)).card := by
      simp only [N, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun w _ => ?_
    have hcard_le : (Finset.univ.filter (fun i : Fin D => c i ∈ E w)).card ≤ (E w).card := by
      refine Finset.card_le_card_of_injOn c ?_ ?_
      · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi; exact hi.2
      · intro i₁ _ i₂ _ heq; exact hc_inj heq
    exact hcard_le.trans (hE_card w)
  -- Relate `∑ w ∈ treeFinset h, (len w - 1)` to total deficiency `≤ d`
  have hlen_split :
      ∑ w ∈ treeFinset h, (len w - 1) =
      (∑ w ∈ treeFinset h, (len w - G.degree w)) +
      (∑ w ∈ treeFinset h, (G.degree w - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have h2 := degree_tree_ge_two h hh1 w hw
    have h3 := hdeg_le w
    dsimp only [G] at h3 ⊢
    omega
  have hdef_tree_le : ∑ w ∈ treeFinset h, (len w - G.degree w) ≤ d :=
    (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hdef_le
  have hdeg_sum := sum_degree_sub_one_tree h hh1
  have hD_pos : 1 ≤ D := Nat.one_le_pow h 3 (by omega)
  have hstep1 : h * D ≤ 2 * ∑ w ∈ treeFinset h, (len w - 1) :=
    hsum_N_lb.trans (Nat.mul_le_mul_left 2 hsum_N_ub)
  rw [hlen_split, mul_add] at hstep1
  have hstep2 : 2 * (∑ w ∈ treeFinset h, (len w - G.degree w)) ≤ 2 * d :=
    Nat.mul_le_mul_left 2 hdef_tree_le
  simp only [G, D] at hstep1 hstep2 hdeg_sum hD_pos
  omega

/-- Main disproof theorem for all heights `h ≥ 8`: `ternaryTreeApex h` has cyclic deficiency
strictly greater than `nVerts h`. -/
theorem not_cyclic_deficiency_ternaryTreeApex (h : ℕ) (hh : 8 ≤ h) :
    ¬ CyclicDeficiencyLe (ternaryTreeApex h) (nVerts h) := by
  intro hd
  have hb := cyclic_deficiency_ternaryTreeApex_ge h (by omega) (nVerts h) hd
  have hnv := two_mul_nVerts h
  have h8 : 8 * 3 ^ h ≤ h * 3 ^ h := Nat.mul_le_mul_right _ hh
  omega

/-- `def_c(G_h) > ((h - 6) / 3) · |V(G_h)|` for every `h ≥ 1`, denominators cleared. The proof
follows an AI-written draft (OpenAI Codex), rechecked here by the Lean kernel. -/
theorem cyclic_deficiency_ternaryTreeApex_ratio (h : ℕ) (hh : 1 ≤ h) (d : ℕ)
    (hd : CyclicDeficiencyLe (ternaryTreeApex h) d) : h * nVerts h < 3 * d + 6 * nVerts h := by
  have hb := cyclic_deficiency_ternaryTreeApex_ge h hh d hd
  have hv := two_mul_nVerts h
  have hm : 2 * (h * nVerts h) = 3 * (h * 3 ^ h) + h := by
    calc _ = h * (2 * nVerts h) := by ring
      _ = h * (3 * 3 ^ h + 1) := by rw [hv]
      _ = _ := by ring
  have hp (k : ℕ) : k < 3 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have := hp h
  omega

/-- `def_c(G_8) ≥ 9844`: from `2 * def_c(G_8) ≥ 3 * 3^8 + 5 = 19688`. -/
theorem not_cyclic_deficiency_ternaryTreeApex_eight :
    ¬ CyclicDeficiencyLe (ternaryTreeApex 8) 9843 := by
  intro hd
  have hb := cyclic_deficiency_ternaryTreeApex_ge 8 (by norm_num) 9843 hd
  norm_num at hb

/-- Disproof of Conjecture 5.4 (Asratian, Casselgren, and Petrosyan, arXiv:1711.04292v1):
there exists a finite simple graph `G` on `n = 9842` vertices whose cyclic deficiency exceeds `n`. -/
theorem not_cyclic_deficiency_le_card_vertices :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], CyclicDeficiencyLe G n) := by
  intro hconj
  exact not_cyclic_deficiency_ternaryTreeApex 8 (by decide)
    (hconj (nVerts 8) (ternaryTreeApex 8))

end CyclicDeficiency
