/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CyclicDeficiency
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Sanity tests for `CyclicDeficiency`

The two sanity checks of the frozen target (`K₃` and `⊥` have cyclic deficiency `0`), small
adjacency and degree checks of the counterexample family `ternaryTreeApex`, small cases of the
ordinary deficiency `DeficiencyLe`, and instances of the compared theorems at heights other than `8`.
-/

@[expose] public section

namespace CyclicDeficiency.Sanity

open CyclicDeficiency

/-- Target sanity check (`K₃` base case): `K₃` admits a cyclic interval `3`-coloring, hence
`CyclicDeficiencyLe (⊤ : SimpleGraph (Fin 3)) 0`. -/
theorem cyclic_deficiency_k3_zero :
    CyclicDeficiencyLe (⊤ : SimpleGraph (Fin 3)) 0 := by
  let α : Sym2 (Fin 3) → Fin 3 := Sym2.lift ⟨fun a b => ⟨(a.1 + b.1) % 3, by omega⟩, by
    intro a b; ext; simp [Nat.add_comm]⟩
  refine ⟨3, by omega, α, ?_, fun v => (2 * v.1 + 1) % 3, fun _ => 2, ?_, ?_, ?_⟩
  · intro u v w huv huw hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [α]
  · intro v; dsimp; omega
  · intro v u hvu
    fin_cases v <;> fin_cases u
    · exact absurd rfl hvu
    · exact ⟨0, by dsimp; omega, by dsimp [α]⟩
    · exact ⟨1, by dsimp; omega, by dsimp [α]⟩
    · exact ⟨1, by dsimp; omega, by dsimp [α]⟩
    · exact absurd rfl hvu
    · exact ⟨0, by dsimp; omega, by dsimp [α]⟩
    · exact ⟨0, by dsimp; omega, by dsimp [α]⟩
    · exact ⟨1, by dsimp; omega, by dsimp [α]⟩
    · exact absurd rfl hvu
  · decide

/-- Target sanity check (empty graph `⊥` on `Fin n`): `CyclicDeficiencyLe ⊥ 0`. -/
theorem cyclic_deficiency_bot_zero (n : ℕ) :
    CyclicDeficiencyLe (⊥ : SimpleGraph (Fin n)) 0 := by
  refine ⟨1, by omega, fun _ => 0, ?_, fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · intro _ _ _ h; cases h
  · intro _; dsimp; omega
  · intro _ _ h; cases h
  · simp

/-- `CyclicDeficiencyLe` is monotone in the bound (so `def_c(K₃) = 0 ≤ 3` as the conjecture
predicts on `K₃`). -/
theorem cyclic_deficiency_k3_le_three :
    CyclicDeficiencyLe (⊤ : SimpleGraph (Fin 3)) 3 := by
  obtain ⟨t, ht, α, hα, start, len, h1, h2, h3⟩ := cyclic_deficiency_k3_zero
  exact ⟨t, ht, α, hα, start, len, h1, h2, by omega⟩

/-- `G_1` has `5` vertices: root `0`, leaves `1, 2, 3`, apex `4`. -/
theorem nVerts_one : nVerts 1 = 5 := by decide

/-- In `G_1`, the root is adjacent to leaf `1`, leaf `3` to the apex, and the root is not
adjacent to the apex. -/
theorem ternaryTreeApex_one_adj :
    (ternaryTreeApex 1).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    (ternaryTreeApex 1).Adj ⟨3, by decide⟩ ⟨4, by decide⟩ ∧
    ¬ (ternaryTreeApex 1).Adj ⟨0, by decide⟩ ⟨4, by decide⟩ := by
  decide +kernel

/-- In `G_2` (`13 + 1` vertices), the apex `13` has degree `9 = 3^2` and the root degree `3`. -/
theorem ternaryTreeApex_two_degrees :
    (ternaryTreeApex 2).degree ⟨13, by decide⟩ = 9 ∧
    (ternaryTreeApex 2).degree ⟨0, by decide⟩ = 3 := by
  decide +kernel

/-- The family theorem at height `9`: `def_c(G_9) > |V(G_9)|`. -/
theorem not_cyclic_deficiency_ternaryTreeApex_nine :
    ¬ CyclicDeficiencyLe (ternaryTreeApex 9) (nVerts 9) :=
  not_cyclic_deficiency_ternaryTreeApex 9 (by norm_num)

/-- The lower bound at height `1` is consistent with `CyclicDeficiencyLe` holding at large `d`:
it only says `2 * d + 15 ≥ 8`. -/
theorem cyclic_deficiency_ternaryTreeApex_ge_one (d : ℕ)
    (hd : CyclicDeficiencyLe (ternaryTreeApex 1) d) : 1 * 3 ^ 1 + 5 ≤ 2 * d + 5 * 3 ^ 1 :=
  cyclic_deficiency_ternaryTreeApex_ge 1 le_rfl d hd

/-- Every graph on `Fin n` (`n ≥ 1`) has finite cyclic deficiency: color `s(a, b)` by `a + b`
in `Fin n` and give every vertex the full interval `[0, n)`. -/
theorem cyclic_deficiency_le_sum {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : CyclicDeficiencyLe G (∑ v : Fin n, (n - G.degree v)) := by
  refine ⟨n, Nat.pos_of_ne_zero (NeZero.ne n),
    Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩, ?_,
    fun _ => 0, fun _ => n, fun _ => le_rfl, ?_, le_rfl⟩
  · intro u v w _ _ hvw h
    exact hvw (by simpa using h)
  · intro v u _
    refine ⟨(v + u).1, (v + u).2, ?_⟩
    rw [Nat.zero_add]; exact (Nat.mod_eq_of_lt (v + u).2).symm

/-- Hypothesis-satisfiability witness for `not_cyclic_deficiency_ternaryTreeApex`: `8 ≤ h` holds. -/
theorem not_cyclic_deficiency_ternaryTreeApex_nonvacuous : ∃ (h : ℕ) (_ : 8 ≤ h), True :=
  ⟨8, le_rfl, trivial⟩

/-- Hypothesis-satisfiability witness for `cyclic_deficiency_ternaryTreeApex_ge`: `G_1` has some
finite cyclic deficiency bound `d`. -/
theorem cyclic_deficiency_ternaryTreeApex_ge_nonvacuous :
    ∃ (h : ℕ) (_ : 1 ≤ h) (d : ℕ) (_ : CyclicDeficiencyLe (ternaryTreeApex h) d), True :=
  haveI : NeZero (nVerts 1) := ⟨by decide⟩
  ⟨1, le_rfl, _, cyclic_deficiency_le_sum (ternaryTreeApex 1), trivial⟩

/-- A single color on the empty graph is a proper edge coloring. -/
theorem isProperEdgeColoring_bot :
    IsProperEdgeColoring (⊥ : SimpleGraph (Fin 2)) (fun _ => (0 : Fin 1)) := by
  intro _ _ _ h; cases h

/-- A single color on `K₃` is not a proper edge coloring: edges `01` and `02` share it. -/
theorem not_isProperEdgeColoring_top_const :
    ¬ IsProperEdgeColoring (⊤ : SimpleGraph (Fin 3)) (fun _ => (0 : Fin 1)) := fun h =>
  h 0 1 2 (by simp) (by simp) (by decide) rfl

/-- `repunit3 2 = 1 + 3 = 4`. -/
theorem repunit3_two : repunit3 2 = 4 := by decide

/-- `repunit3 2 ≠ 5`. -/
theorem repunit3_two_ne : repunit3 2 ≠ 5 := by decide

/-- `T_{3,2}` has `4` internal vertices. -/
theorem nInternal_two : nInternal 2 = 4 := by decide

/-- `nInternal 2 ≠ 13` (that is the tree size). -/
theorem nInternal_two_ne : nInternal 2 ≠ 13 := by decide

/-- `T_{3,2}` has `1 + 3 + 9 = 13` vertices. -/
theorem nTree_two : nTree 2 = 13 := by decide

/-- `nTree 2 ≠ 4` (that is the internal-vertex count). -/
theorem nTree_two_ne : nTree 2 ≠ 4 := by decide

/-- `ternaryTreeApex` is symmetric and loopless, and siblings are not adjacent: in `G_1`, leaf `2`
is adjacent to its parent `0`, `0` is not adjacent to itself, and leaves `1`, `2` are not adjacent. -/
theorem ternaryTreeApex_one_symm_loopless :
    (ternaryTreeApex 1).Adj ⟨2, by decide⟩ ⟨0, by decide⟩ ∧
    ¬ (ternaryTreeApex 1).Adj ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    ¬ (ternaryTreeApex 1).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
  decide +kernel

/-- `G_8` has `(3^9 - 1) / 2 + 1 = 9842` vertices (the instance size named in the source). -/
theorem nVerts_eight : nVerts 8 = 9842 := by decide

/-- In `addPendants G p`, two original vertices are adjacent iff they are adjacent in `G`. -/
theorem pendant_adj_inl_inl {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ) (u v : Fin n) :
    (addPendants G p).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  change Sum.inl u ≠ Sum.inl v ∧ (G.Adj u v ∨ G.Adj v u) ↔ G.Adj u v
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => G.ne_of_adj h (Sum.inl_injective e), Or.inl h⟩

/-- In `addPendants G p`, the original vertex `u` is adjacent to the pendant vertex `w` iff `w`
hangs at `u`. -/
theorem pendant_adj_inl_inr {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ) (u : Fin n)
    (w : (v : Fin n) × Fin (p v)) :
    (addPendants G p).Adj (Sum.inl u) (Sum.inr w) ↔ u = w.1 := by
  change Sum.inl u ≠ Sum.inr w ∧ (u = w.1 ∨ False) ↔ u = w.1
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.elim
  · intro h
    exact ⟨Sum.inl_ne_inr, Or.inl h⟩

/-- In `addPendants`, a vertex is adjacent to its own pendant, and two pendants are not adjacent. -/
theorem addPendants_one_adj :
    (addPendants (⊥ : SimpleGraph (Fin 1)) (fun _ => 2)).Adj (.inl 0) (.inr ⟨0, 1⟩) ∧
    ¬ (addPendants (⊥ : SimpleGraph (Fin 1)) (fun _ => 2)).Adj (.inr ⟨0, 0⟩) (.inr ⟨0, 1⟩) := by
  refine ⟨(pendant_adj_inl_inr _ _ 0 ⟨0, 1⟩).2 rfl, ?_⟩
  rintro ⟨-, h | h⟩ <;> exact h

/-- With no pendants, the empty graph has no edges. -/
theorem addPendants_bot_not_adj (n : ℕ) (a b : Fin n ⊕ ((v : Fin n) × Fin ((fun _ => 0) v))) :
    ¬ (addPendants (⊥ : SimpleGraph (Fin n)) (fun _ => 0)).Adj a b := by
  rcases a with u | ⟨_, i⟩
  · rcases b with v | ⟨_, j⟩
    · rw [pendant_adj_inl_inl]
      exact fun h => h
    · exact j.elim0
  · exact i.elim0

/-- Ordinary deficiency of the empty graph is `0`. -/
theorem deficiency_bot_zero (n : ℕ) : DeficiencyLe (⊥ : SimpleGraph (Fin n)) 0 := by
  refine ⟨fun _ => 0, by simp, fun _ => 0, ⟨fun u v _ h => (addPendants_bot_not_adj n u v h).elim,
    fun u => ?_⟩⟩
  constructor
  intro x hx
  obtain ⟨v, hv, -⟩ := hx
  exact (addPendants_bot_not_adj n u v hv).elim

/-- One color on the single edge of `K₂` (no pendants) is an interval coloring. -/
theorem isIntervalColoring_k2_const :
    IsIntervalColoring (addPendants (⊤ : SimpleGraph (Fin 2)) (fun _ => 0)) (fun _ => 0) := by
  refine ⟨?_, fun u => ?_⟩
  · intro u v w huv huw hvw
    rcases u with u | ⟨_, i⟩
    swap
    · exact i.elim0
    rcases v with v | ⟨_, i⟩
    swap
    · exact i.elim0
    rcases w with w | ⟨_, i⟩
    swap
    · exact i.elim0
    rw [pendant_adj_inl_inl, SimpleGraph.top_adj, ne_eq, Fin.ext_iff] at huv huw
    have := u.2
    have := v.2
    have := w.2
    exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hvw
  · constructor
    intro x hx y hy z hz
    obtain ⟨v, hv, hxv⟩ := hx
    obtain ⟨_, _, hyw⟩ := hy
    have : x = 0 := hxv.symm
    have : y = 0 := hyw.symm
    obtain ⟨_, _⟩ := Set.mem_Icc.1 hz
    exact ⟨v, hv, (show (0 : ℕ) = z by omega)⟩

/-- Ordinary deficiency of `K₂` is `0`: one color on its single edge is an interval coloring. -/
theorem deficiency_k2_zero : DeficiencyLe (⊤ : SimpleGraph (Fin 2)) 0 :=
  ⟨fun _ => 0, by simp, fun _ => 0, isIntervalColoring_k2_const⟩

/-- Hypothesis-satisfiability witness for `cyclicDeficiencyLe_of_deficiencyLe`: its hypothesis
`DeficiencyLe G d` holds for `K₂` and `d = 0`. -/
theorem cyclicDeficiencyLe_of_deficiencyLe_nonvacuous :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (d : ℕ)
      (_ : DeficiencyLe G d), True :=
  ⟨2, ⊤, inferInstance, 0, deficiency_k2_zero, trivial⟩

/-- `def_c(K₂) = 0`, through `def_c ≤ def`. -/
theorem cyclic_deficiency_k2_zero : CyclicDeficiencyLe (⊤ : SimpleGraph (Fin 2)) 0 :=
  cyclicDeficiencyLe_of_deficiencyLe _ 0 deficiency_k2_zero

/-- One color on `K₃` (no pendants) is not an interval coloring: edges `01` and `02` share it. -/
theorem not_isIntervalColoring_k3_const :
    ¬ IsIntervalColoring (addPendants (⊤ : SimpleGraph (Fin 3)) (fun _ => 0)) (fun _ => 0) :=
  fun h => h.1 (.inl 0) (.inl 1) (.inl 2)
    ((pendant_adj_inl_inl _ _ 0 1).2 (by decide))
    ((pendant_adj_inl_inl _ _ 0 2).2 (by decide))
    (fun e => absurd (Sum.inl_injective e) (by decide)) rfl

/-- The ordinary-deficiency family theorem at height `9`: `def(G_9) > |V(G_9)|`. -/
theorem not_deficiency_ternaryTreeApex_nine :
    ¬ DeficiencyLe (ternaryTreeApex 9) (nVerts 9) :=
  not_deficiency_ternaryTreeApex 9 (by norm_num)

/-- The ratio bound at height `1`, applied to the finite bound of `cyclic_deficiency_le_sum`. -/
theorem cyclic_deficiency_ternaryTreeApex_ratio_one :
    ∃ d, CyclicDeficiencyLe (ternaryTreeApex 1) d ∧ 1 * nVerts 1 < 3 * d + 6 * nVerts 1 :=
  haveI : NeZero (nVerts 1) := ⟨by decide⟩
  ⟨_, cyclic_deficiency_le_sum (ternaryTreeApex 1),
    cyclic_deficiency_ternaryTreeApex_ratio 1 le_rfl _ (cyclic_deficiency_le_sum _)⟩

/-- Affirmative check for `incidentColors`: on `K₃` with `α(a, b) = (a + b) mod 3`,
color `1` lies in `incidentColors` at vertex `0`. -/
theorem incidentColors_k3_pos :
    (1 : Fin 3) ∈ incidentColors (⊤ : SimpleGraph (Fin 3))
      (Sym2.lift ⟨fun a b => ⟨(a.1 + b.1) % 3, by omega⟩, by
        intro a b; ext; simp [Nat.add_comm]⟩) (0 : Fin 3) := by
  refine Finset.mem_image.2 ⟨(1 : Fin 3), ?_, ?_⟩
  · simp
  · simp only [Sym2.lift_mk]; rfl

/-- Negative check for `incidentColors`: on `K₃` with `α(a, b) = (a + b) mod 3`,
color `0` does not lie in `incidentColors` at vertex `0`. -/
theorem incidentColors_k3_neg :
    (0 : Fin 3) ∉ incidentColors (⊤ : SimpleGraph (Fin 3))
      (Sym2.lift ⟨fun a b => ⟨(a.1 + b.1) % 3, by omega⟩, by
        intro a b; ext; simp [Nat.add_comm]⟩) (0 : Fin 3) := by
  intro h
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 h
  rw [SimpleGraph.mem_neighborFinset] at hu
  fin_cases u
  · exact absurd rfl hu
  · simp only [Sym2.lift_mk] at heq; exact absurd (congrArg Fin.val heq) (by decide)
  · simp only [Sym2.lift_mk] at heq; exact absurd (congrArg Fin.val heq) (by decide)

/-- Affirmative check for `IsCyclicInterval`: the wrap-around pair `{0, 3}` in `Fin 4` is a cyclic
interval modulo `4` (its complement `{1, 2}` is an interval). -/
theorem isCyclicInterval_wrap_pos :
    IsCyclicInterval ({(0 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) := by
  right
  constructor
  intro a ha b hb x hx
  rw [Finset.mem_coe, Finset.mem_sdiff] at ha hb ⊢
  obtain ⟨hax, hxb⟩ := Set.mem_Icc.1 hx
  have h1 : a.1 ≤ x.1 := hax
  have h2 : x.1 ≤ b.1 := hxb
  have ha' : a ≠ 0 ∧ a ≠ 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ha.2
  have hb' : b ≠ 0 ∧ b ≠ 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hb.2
  have ha0 : a.1 ≠ 0 := fun e => ha'.1 (Fin.ext e)
  have ha3 : a.1 ≠ 3 := fun e => ha'.2 (Fin.ext e)
  have hb0 : b.1 ≠ 0 := fun e => hb'.1 (Fin.ext e)
  have hb3 : b.1 ≠ 3 := fun e => hb'.2 (Fin.ext e)
  have ha_lt : a.1 < 4 := a.2
  have hb_lt : b.1 < 4 := b.2
  refine ⟨Finset.mem_univ x, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun e => by have h0 : x.1 = 0 := congrArg Fin.val e; omega,
         fun e => by have h3 : x.1 = 3 := congrArg Fin.val e; omega⟩

/-- Negative check for `IsCyclicInterval`: `{0, 2}` in `Fin 4` is not a cyclic interval modulo `4`
(neither `{0, 2}` nor its complement `{1, 3}` is order-connected). -/
theorem isCyclicInterval_nonadj_neg :
    ¬ IsCyclicInterval ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) := by
  rintro (hOrd | hComp)
  · have h0 : (0 : Fin 4) ∈ (({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) : Set (Fin 4)) := by
      simp
    have h2 : (2 : Fin 4) ∈ (({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) : Set (Fin 4)) := by
      simp
    have h01 : (0 : Fin 4) ≤ (1 : Fin 4) := by decide
    have h12 : (1 : Fin 4) ≤ (2 : Fin 4) := by decide
    have h1 : (1 : Fin 4) ∈ ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) :=
      Finset.mem_coe.1 (hOrd.out h0 h2 (Set.mem_Icc.2 ⟨h01, h12⟩))
    exact absurd h1 (by decide)
  · have h1 : (1 : Fin 4) ∈
        ((Finset.univ \ ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) : Finset (Fin 4)) : Set (Fin 4)) :=
      Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by decide⟩)
    have h3 : (3 : Fin 4) ∈
        ((Finset.univ \ ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) : Finset (Fin 4)) : Set (Fin 4)) :=
      Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by decide⟩)
    have h12 : (1 : Fin 4) ≤ (2 : Fin 4) := by decide
    have h23 : (2 : Fin 4) ≤ (3 : Fin 4) := by decide
    have h2 : (2 : Fin 4) ∈ (Finset.univ \ ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4))) :=
      Finset.mem_coe.1 (hComp.out h1 h3 (Set.mem_Icc.2 ⟨h12, h23⟩))
    exact (Finset.mem_sdiff.1 h2).2 (by decide)

/-- Affirmative check for `CyclicDeficiencyAddLe`: `K₃` has colour-addition cyclic deficiency `0`. -/
theorem cyclicDeficiencyAddLe_k3_zero :
    CyclicDeficiencyAddLe (⊤ : SimpleGraph (Fin 3)) 0 :=
  (cyclicDeficiencyLe_iff_addLe (⊤ : SimpleGraph (Fin 3)) 0).1 cyclic_deficiency_k3_zero

/-- Negative check for `CyclicDeficiencyAddLe`: `G_8` does not satisfy `CyclicDeficiencyAddLe`
at budget `9843`. -/
theorem not_cyclicDeficiencyAddLe_g8 :
    ¬ CyclicDeficiencyAddLe (ternaryTreeApex 8) 9843 := fun h =>
  not_cyclic_deficiency_ternaryTreeApex_eight
    ((cyclicDeficiencyLe_iff_addLe (ternaryTreeApex 8) 9843).2 h)

/-- Hypothesis-satisfiability witness for `isCyclicInterval_iff_arc`. -/
theorem isCyclicInterval_iff_arc_nonvacuous :
    ∃ (t : ℕ) (_ : 1 ≤ t) (A : Finset (Fin t)), True :=
  ⟨4, by decide, {(0 : Fin 4), (3 : Fin 4)}, trivial⟩

/-- Hypothesis-satisfiability witness for `cyclicDeficiencyLe_iff_addLe`. -/
theorem cyclicDeficiencyLe_iff_addLe_nonvacuous :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (d : ℕ), True :=
  ⟨3, ⊤, inferInstance, 0, trivial⟩

/-- Hypothesis-satisfiability witness for `degree_le_arc_len`. -/
theorem degree_le_arc_len_nonvacuous :
    ∃ (n t : ℕ) (_ : 1 ≤ t) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
      (α : Sym2 (Fin n) → Fin t) (_ : IsProperEdgeColoring G α) (v : Fin n)
      (start len : ℕ) (_ : len ≤ t)
      (_ : ∀ u : Fin n, G.Adj v u → ∃ j < len, (α s(v, u)).1 = (start + j) % t), True :=
  ⟨1, 1, le_rfl, ⊥, inferInstance, fun _ => 0, fun _ _ _ h => h.elim, 0, 0, 0, Nat.zero_le 1,
    fun _ h => h.elim, trivial⟩

/-- Hypothesis-satisfiability witness for `cyclic_deficiency_ternaryTreeApex_le`. -/
theorem cyclic_deficiency_ternaryTreeApex_le_nonvacuous :
    ∃ (h : ℕ) (_ : 2 ≤ h), True :=
  ⟨2, le_rfl, trivial⟩

/-- Hypothesis-satisfiability witness for `cyclic_deficiency_ternaryTreeApex_le_linear`. -/
theorem cyclic_deficiency_ternaryTreeApex_le_linear_nonvacuous :
    ∃ (h : ℕ) (_ : 1 ≤ h), True :=
  ⟨1, le_rfl, trivial⟩

/-- Concrete height-2 consequence of the midpoint upper bound: `def_c(G_2) ≤ 4`. -/
theorem cyclic_deficiency_ternaryTreeApex_two_le_four :
    ∃ d : ℕ, CyclicDeficiencyLe (ternaryTreeApex 2) d ∧ d ≤ 4 := by
  obtain ⟨d, hd, hle⟩ := cyclic_deficiency_ternaryTreeApex_le 2 le_rfl
  norm_num at hle
  exact ⟨d, hd, by omega⟩

/-- Hypothesis-satisfiability witness for `cyclicDeficiencySet_add_le_iff_arc`. -/
theorem cyclicDeficiencySet_add_le_iff_arc_nonvacuous :
    ∃ (t : ℕ) (_ : 1 ≤ t) (A : Finset (Fin t)) (d : ℕ), True :=
  ⟨4, by decide, {(0 : Fin 4), (2 : Fin 4)}, 1, trivial⟩

/-- Concrete check for `cyclicDeficiencySet_add_le_iff_arc`: `{0, 2}` in `Fin 4` is covered
by the length-3 arc `[0, 1, 2]`, so adding at most `1` element makes it a cyclic interval. -/
theorem cyclicDeficiencySet_add_le_iff_arc_ex :
    ∃ B : Finset (Fin 4),
      IsCyclicInterval (({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) ∪ B) ∧ B.card ≤ 1 := by
  refine (cyclicDeficiencySet_add_le_iff_arc (by decide : 1 ≤ 4)
    ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) 1).2 ⟨0, 3, by decide, ?_, by decide⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

/-- Hypothesis-satisfiability witness for `cyclic_deficiency_ternaryTreeApex_le_nVerts_of_le_five`. -/
theorem cyclic_deficiency_ternaryTreeApex_le_nVerts_of_le_five_nonvacuous :
    ∃ (h : ℕ) (_ : 1 ≤ h) (_ : h ≤ 5), True :=
  ⟨5, by decide, le_rfl, trivial⟩

/-- Affirmative check for `cyclicDeficiency`: `def_c(G_1) = 0`. -/
theorem cyclicDeficiency_ternaryTreeApex_one_eq_zero :
    cyclicDeficiency (ternaryTreeApex 1) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le cyclic_deficiency_ternaryTreeApex_one)

/-- Affirmative check for `cyclicDeficiency`: `def_c(G_2) ≤ 1`. -/
theorem cyclicDeficiency_ternaryTreeApex_two_le_one :
    cyclicDeficiency (ternaryTreeApex 2) ≤ 1 := by
  have h := (cyclic_deficiency_ternaryTreeApex_sandwich 2 le_rfl).2
  norm_num at h
  omega

/-- Negative check for `cyclicDeficiency`: `def_c(G_8) ≥ 9844` (so `def_c(G_8) ≠ 9843`). -/
theorem cyclicDeficiency_ternaryTreeApex_eight_ne :
    cyclicDeficiency (ternaryTreeApex 8) ≠ 9843 := by
  intro heq
  have h := (cyclic_deficiency_ternaryTreeApex_sandwich 8 (by decide)).1
  rw [heq] at h
  norm_num at h

/-- Concrete check at `h = 5`: `U_5 = 364 ≤ 365 = |V(G_5)|`. -/
theorem cyclicDeficiency_ternaryTreeApex_five_le_364 :
    cyclicDeficiency (ternaryTreeApex 5) ≤ 364 ∧ nVerts 5 = 365 := by
  refine ⟨?_, by decide⟩
  have h := (cyclic_deficiency_ternaryTreeApex_sandwich 5 (by decide)).2
  norm_num at h
  omega

end CyclicDeficiency.Sanity
