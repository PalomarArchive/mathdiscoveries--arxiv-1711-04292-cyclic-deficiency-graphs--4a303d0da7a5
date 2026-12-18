module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CyclicDeficiency.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Common

/-!
# Arc-cover vs. colour-addition equivalence

Proves the four cyclic-interval and arc-cover equivalence results:
1. `isCyclicInterval_iff_arc`: for `t ≥ 1`, a subset `A ⊆ Fin t` is a cyclic interval modulo `t`
   (`A` or `Finset.univ \ A` is `Set.OrdConnected`) iff it is a cyclic arc
   `{start + j mod t : j < len}` of length `len ≤ t`.
2. `degree_le_arc_len`: under any proper `t`-edge coloring (`t ≥ 1`), a cyclic arc of length
   `len ≤ t` covering the incident colors at `v` satisfies `G.degree v ≤ len`.
3. `cyclicDeficiencyLe_iff_addLe`: the arc-cover definition `CyclicDeficiencyLe G d` is
   equivalent to the colour-addition definition `CyclicDeficiencyAddLe G d`.
4. `cyclicDeficiencySet_add_le_iff_arc`: for fixed `t ≥ 1`, `A : Finset (Fin t)`, and `d : ℕ`,
   `A` can be completed to a cyclic interval modulo `t` by adding at most `d` elements iff `A` is
   covered by a cyclic arc of length `len ≤ t` with `len ≤ A.card + d`.
-/

@[expose] public section

namespace CyclicDeficiency

/-- The cyclic arc `{start + j mod t : j < len}` as a finite subset of `Fin t`. -/
private def arcFinset (t start len : ℕ) (ht : 1 ≤ t) : Finset (Fin t) :=
  (Finset.range len).image fun j => ⟨(start + j) % t, Nat.mod_lt _ (by omega)⟩

private lemma mem_arcFinset {t start len : ℕ} (ht : 1 ≤ t) (x : Fin t) :
    x ∈ arcFinset t start len ht ↔ ∃ j < len, x.1 = (start + j) % t := by
  simp only [arcFinset, Finset.mem_image, Finset.mem_range, Fin.ext_iff]
  constructor
  · rintro ⟨j, hj, hjeq⟩
    exact ⟨j, hj, hjeq.symm⟩
  · rintro ⟨j, hj, hjeq⟩
    exact ⟨j, hj, hjeq.symm⟩

private lemma card_arcFinset {t start len : ℕ} (ht : 1 ≤ t) (hlen : len ≤ t) :
    (arcFinset t start len ht).card = len := by
  unfold arcFinset
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range len
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hmod : (start + j₁) % t = (start + j₂) % t := congrArg Fin.val heq
    set s := start % t
    have hs : s < t := Nat.mod_lt _ (by omega)
    have hmod_s : ∀ j : ℕ, (start + j) % t = (s + j) % t := fun j => by
      rw [Nat.add_mod start j t, Nat.add_mod s j t]
      dsimp only [s]
      rw [Nat.mod_mod]
    rw [hmod_s j₁, hmod_s j₂] at hmod
    have hmod_eval : ∀ j : ℕ, j < t →
        (s + j) % t = if s + j < t then s + j else s + j - t := by
      intro j hj
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsplit : s + j = t + (s + j - t) := by omega
        conv_lhs => rw [hsplit]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_eval j₁ (by omega), hmod_eval j₂ (by omega)] at hmod
    split_ifs at hmod <;> omega

private lemma isCyclicInterval_of_arc {t : ℕ} (ht : 1 ≤ t) (A : Finset (Fin t))
    (start len : ℕ) (hlen : len ≤ t)
    (hA : ∀ x : Fin t, x ∈ A ↔ ∃ j < len, x.1 = (start + j) % t) :
    IsCyclicInterval A := by
  set s := start % t
  have hs : s < t := Nat.mod_lt _ (by omega)
  have hmod_s : ∀ j : ℕ, (start + j) % t = (s + j) % t := fun j => by
    rw [Nat.add_mod start j t, Nat.add_mod s j t]
    dsimp only [s]
    rw [Nat.mod_mod]
  by_cases hlen0 : len = 0
  · left
    constructor
    intro a ha _ _ _ _
    rw [Finset.mem_coe] at ha
    obtain ⟨j, hj, _⟩ := (hA a).1 ha
    omega
  · by_cases hlent : len = t
    · left
      constructor
      intro _ _ _ _ x _
      rw [Finset.mem_coe]
      refine (hA x).2 ⟨(x.1 + t - s) % t, ?_, ?_⟩
      · rw [hlent]; exact Nat.mod_lt _ (by omega)
      · rw [hmod_s, Nat.add_mod s ((x.1 + t - s) % t) t, Nat.mod_mod (x.1 + t - s) t,
          ← Nat.add_mod s (x.1 + t - s) t]
        have heq : s + (x.1 + t - s) = t + x.1 := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt x.2]
    · by_cases hnowrap : s + len ≤ t
      · have hchar : ∀ x : Fin t, x ∈ A ↔ s ≤ x.1 ∧ x.1 < s + len := by
          intro x
          rw [hA x]
          constructor
          · rintro ⟨j, hj, hjeq⟩
            rw [hmod_s, Nat.mod_eq_of_lt (by omega)] at hjeq
            omega
          · rintro ⟨hx1, hx2⟩
            refine ⟨x.1 - s, by omega, ?_⟩
            rw [hmod_s, show s + (x.1 - s) = x.1 by omega, Nat.mod_eq_of_lt x.2]
        left
        constructor
        intro a ha b hb x hx
        rw [Finset.mem_coe, hchar] at ha hb ⊢
        obtain ⟨hax, hxb⟩ := Set.mem_Icc.1 hx
        have ha' : a.1 ≤ x.1 := hax
        have hb' : x.1 ≤ b.1 := hxb
        omega
      · have hchar : ∀ x : Fin t, x ∈ A ↔ s ≤ x.1 ∨ x.1 < s + len - t := by
          intro x
          have hx_lt : x.1 < t := x.2
          rw [hA x]
          constructor
          · rintro ⟨j, hj, hjeq⟩
            rw [hmod_s] at hjeq
            by_cases hlt : s + j < t
            · rw [Nat.mod_eq_of_lt hlt] at hjeq; omega
            · have hsplit : s + j = t + (s + j - t) := by omega
              rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hjeq
              omega
          · rintro (hge | hlt)
            · refine ⟨x.1 - s, by omega, ?_⟩
              rw [hmod_s, show s + (x.1 - s) = x.1 by omega, Nat.mod_eq_of_lt x.2]
            · refine ⟨x.1 + (t - s), by omega, ?_⟩
              rw [hmod_s, show s + (x.1 + (t - s)) = t + x.1 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt x.2]
        right
        constructor
        intro a ha b hb x hx
        rw [Finset.mem_coe, Finset.mem_sdiff] at ha hb ⊢
        have ha' := mt (hchar a).2 ha.2
        have hb' := mt (hchar b).2 hb.2
        obtain ⟨hax, hxb⟩ := Set.mem_Icc.1 hx
        have hax' : a.1 ≤ x.1 := hax
        have hxb' : x.1 ≤ b.1 := hxb
        refine ⟨Finset.mem_univ x, ?_⟩
        rw [hchar]
        omega

private lemma arc_of_isCyclicInterval {t : ℕ} (_ht : 1 ≤ t) (A : Finset (Fin t))
    (hI : IsCyclicInterval A) :
    ∃ (start len : ℕ), len ≤ t ∧
      ∀ x : Fin t, x ∈ A ↔ ∃ j < len, x.1 = (start + j) % t := by
  rcases hI with hOrd | hCompOrd
  · by_cases hne : A.Nonempty
    · let a := A.min' hne
      let b := A.max' hne
      have hab : a ≤ b := A.min'_le b (A.max'_mem hne)
      have ha_le_b : a.1 ≤ b.1 := hab
      have hb_lt : b.1 < t := b.2
      have hchar : ∀ x : Fin t, x ∈ A ↔ a.1 ≤ x.1 ∧ x.1 ≤ b.1 := by
        intro x
        constructor
        · intro hx
          exact ⟨A.min'_le x hx, A.le_max' x hx⟩
        · rintro ⟨h1, h2⟩
          have hax : a ≤ x := h1
          have hxb : x ≤ b := h2
          exact Finset.mem_coe.1
            (hOrd.out (Finset.mem_coe.2 (A.min'_mem hne)) (Finset.mem_coe.2 (A.max'_mem hne))
              (Set.mem_Icc.2 ⟨hax, hxb⟩))
      refine ⟨a.1, b.1 - a.1 + 1, by omega, fun x => ?_⟩
      rw [hchar x]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨x.1 - a.1, by omega, ?_⟩
        rw [show a.1 + (x.1 - a.1) = x.1 by omega, Nat.mod_eq_of_lt x.2]
      · rintro ⟨j, hj, hjeq⟩
        have hlt : a.1 + j < t := by omega
        rw [Nat.mod_eq_of_lt hlt] at hjeq
        omega
    · refine ⟨0, 0, Nat.zero_le t, fun x => ?_⟩
      constructor
      · intro hx; exact (hne ⟨x, hx⟩).elim
      · rintro ⟨j, hj, _⟩; omega
  · set B : Finset (Fin t) := Finset.univ \ A
    by_cases hne : B.Nonempty
    · let a := B.min' hne
      let b := B.max' hne
      have hab : a ≤ b := B.min'_le b (B.max'_mem hne)
      have hBchar : ∀ x : Fin t, x ∈ B ↔ a.1 ≤ x.1 ∧ x.1 ≤ b.1 := by
        intro x
        constructor
        · intro hx
          exact ⟨B.min'_le x hx, B.le_max' x hx⟩
        · rintro ⟨h1, h2⟩
          have hax : a ≤ x := h1
          have hxb : x ≤ b := h2
          exact Finset.mem_coe.1
            (hCompOrd.out (Finset.mem_coe.2 (B.min'_mem hne)) (Finset.mem_coe.2 (B.max'_mem hne))
              (Set.mem_Icc.2 ⟨hax, hxb⟩))
      have hAchar : ∀ x : Fin t, x ∈ A ↔ x.1 < a.1 ∨ b.1 < x.1 := by
        intro x
        have hnotB : x ∈ A ↔ x ∉ B := by simp [B]
        rw [hnotB, hBchar x]
        constructor <;> intro h <;> omega
      refine ⟨b.1 + 1, t - (b.1 - a.1 + 1), Nat.sub_le _ _, fun x => ?_⟩
      rw [hAchar x]
      have ha_le_b : a.1 ≤ b.1 := hab
      have hb_lt : b.1 < t := b.2
      constructor
      · rintro (hlt | hgt)
        · refine ⟨t - (b.1 + 1) + x.1, by omega, ?_⟩
          have heq : b.1 + 1 + (t - (b.1 + 1) + x.1) = t + x.1 := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt x.2]
        · refine ⟨x.1 - (b.1 + 1), by have := x.2; omega, ?_⟩
          rw [show b.1 + 1 + (x.1 - (b.1 + 1)) = x.1 by omega, Nat.mod_eq_of_lt x.2]
      · rintro ⟨j, hj, hjeq⟩
        by_cases hlt : b.1 + 1 + j < t
        · rw [Nat.mod_eq_of_lt hlt] at hjeq; omega
        · have hsplit : b.1 + 1 + j = t + (b.1 + 1 + j - t) := by omega
          rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hjeq
          omega
    · refine ⟨0, t, le_rfl, fun x => ?_⟩
      have hxA : x ∈ A := by
        by_contra hnot
        exact hne ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hnot⟩⟩
      constructor
      · intro _
        exact ⟨x.1, x.2, by rw [Nat.zero_add, Nat.mod_eq_of_lt x.2]⟩
      · intro _; exact hxA

/-- Cyclic-interval arc equivalence: for `t ≥ 1`, a subset `A ⊆ Fin t` is a cyclic interval
modulo `t` iff it is an arc `{start + j mod t : j < len}` of length `len ≤ t`. -/
theorem isCyclicInterval_iff_arc {t : ℕ} (ht : 1 ≤ t) (A : Finset (Fin t)) :
    IsCyclicInterval A ↔
      ∃ (start len : ℕ), len ≤ t ∧
        ∀ x : Fin t, x ∈ A ↔ ∃ j < len, x.1 = (start + j) % t :=
  ⟨arc_of_isCyclicInterval ht A, fun ⟨start, len, hlen, hA⟩ =>
    isCyclicInterval_of_arc ht A start len hlen hA⟩

private lemma card_incidentColors {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : Sym2 (Fin n) → Fin t) (hα : IsProperEdgeColoring G α) (v : Fin n) :
    (incidentColors G α v).card = G.degree v := by
  unfold incidentColors
  rw [Finset.card_image_of_injOn]
  · rfl
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    by_contra hne
    exact hα v u₁ u₂ hu₁ hu₂ hne heq

/-- Covering-arc degree bound: under any proper `t`-edge coloring (`t ≥ 1`), an arc of length
`len ≤ t` covering the incident colors at `v` satisfies `G.degree v ≤ len` (so `len - G.degree v`
never truncates). -/
theorem degree_le_arc_len {n t : ℕ} (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : Sym2 (Fin n) → Fin t) (hα : IsProperEdgeColoring G α) (v : Fin n)
    (start len : ℕ) (hlen : len ≤ t)
    (hcov : ∀ u : Fin n, G.Adj v u → ∃ j < len, (α s(v, u)).1 = (start + j) % t) :
    G.degree v ≤ len := by
  have hsub : incidentColors G α v ⊆ arcFinset t start len ht := by
    intro c hc
    rw [incidentColors, Finset.mem_image] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact (mem_arcFinset ht _).2 (hcov u hu)
  calc G.degree v = (incidentColors G α v).card := (card_incidentColors G α hα v).symm
    _ ≤ (arcFinset t start len ht).card := Finset.card_le_card hsub
    _ = len := card_arcFinset ht hlen

/-- Arc-cover vs. colour-addition equivalence: equivalence between the arc-cover definition
`CyclicDeficiencyLe G d` and the colour-addition definition `CyclicDeficiencyAddLe G d`. -/
theorem cyclicDeficiencyLe_iff_addLe {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) : CyclicDeficiencyLe G d ↔ CyclicDeficiencyAddLe G d := by
  constructor
  · rintro ⟨t, ht, α, hα, start, len, hlen, hcov, hsum⟩
    refine ⟨t, ht, α, hα, fun v => arcFinset t (start v) (len v) ht \ incidentColors G α v, ?_, ?_⟩
    · intro v
      have hsub : incidentColors G α v ⊆ arcFinset t (start v) (len v) ht := by
        intro c hc
        rw [incidentColors, Finset.mem_image] at hc
        obtain ⟨u, hu, rfl⟩ := hc
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact (mem_arcFinset ht _).2 (hcov v u hu)
      have hunion_eq :
          incidentColors G α v ∪ (arcFinset t (start v) (len v) ht \ incidentColors G α v) =
            arcFinset t (start v) (len v) ht := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hx | ⟨hx, _⟩)
          · exact hsub hx
          · exact hx
        · intro hx
          by_cases hxi : x ∈ incidentColors G α v
          · exact Or.inl hxi
          · exact Or.inr ⟨hx, hxi⟩
      rw [hunion_eq]
      exact (isCyclicInterval_iff_arc ht _).2 ⟨start v, len v, hlen v, mem_arcFinset ht⟩
    · refine le_trans (Finset.sum_le_sum fun v _ => ?_) hsum
      have hsub : incidentColors G α v ⊆ arcFinset t (start v) (len v) ht := by
        intro c hc
        rw [incidentColors, Finset.mem_image] at hc
        obtain ⟨u, hu, rfl⟩ := hc
        rw [SimpleGraph.mem_neighborFinset] at hu
        exact (mem_arcFinset ht _).2 (hcov v u hu)
      have hdisj : Disjoint (arcFinset t (start v) (len v) ht \ incidentColors G α v)
          (incidentColors G α v) :=
        Finset.disjoint_left.2 fun _ hx1 hx2 => (Finset.mem_sdiff.1 hx1).2 hx2
      have hunion : (arcFinset t (start v) (len v) ht \ incidentColors G α v) ∪
          incidentColors G α v = arcFinset t (start v) (len v) ht := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · exact hsub hx
        · intro hx
          by_cases hxi : x ∈ incidentColors G α v
          · exact Or.inr hxi
          · exact Or.inl ⟨hx, hxi⟩
      have hcard_add : (arcFinset t (start v) (len v) ht \ incidentColors G α v).card +
          (incidentColors G α v).card = (arcFinset t (start v) (len v) ht).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [card_incidentColors G α hα v, card_arcFinset ht (hlen v)] at hcard_add
      dsimp only
      omega
  · rintro ⟨t, ht, α, hα, B, hB, hsum⟩
    have harc : ∀ v : Fin n, ∃ (st : ℕ) (ln : ℕ), ln ≤ t ∧
        ∀ x : Fin t, x ∈ incidentColors G α v ∪ B v ↔ ∃ j < ln, x.1 = (st + j) % t :=
      fun v => (isCyclicInterval_iff_arc ht _).1 (hB v)
    choose start len hlen hmem using harc
    refine ⟨t, ht, α, hα, start, len, hlen, ?_, ?_⟩
    · intro v u hvu
      refine (hmem v (α s(v, u))).1 (Finset.mem_union_left _ ?_)
      unfold incidentColors
      refine Finset.mem_image.2 ⟨u, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hvu
    · refine le_trans (Finset.sum_le_sum fun v _ => ?_) hsum
      have heq : arcFinset t (start v) (len v) ht = incidentColors G α v ∪ B v := by
        ext x
        rw [mem_arcFinset ht, hmem v x]
      have hcard_len : len v = (incidentColors G α v ∪ B v).card := by
        rw [← heq, card_arcFinset ht (hlen v)]
      have hcard_le : (incidentColors G α v ∪ B v).card ≤
          (incidentColors G α v).card + (B v).card := Finset.card_union_le _ _
      rw [card_incidentColors G α hα v] at hcard_le
      omega

/-- Per-set arc-cover vs. colour-addition budget equivalence: for `t ≥ 1`, `A : Finset (Fin t)`,
and `d : ℕ`, `A` can be completed to a cyclic interval modulo `t` by adding at most `d` elements
of `Fin t` iff `A` is covered by a cyclic arc `{start + j mod t : j < len}` of length `len ≤ t`
with `len ≤ A.card + d` (since `A ⊆ arc` implies `A.card ≤ len`, avoiding `Nat.sub` truncation). -/
theorem cyclicDeficiencySet_add_le_iff_arc {t : ℕ} (ht : 1 ≤ t) (A : Finset (Fin t)) (d : ℕ) :
    (∃ B : Finset (Fin t), IsCyclicInterval (A ∪ B) ∧ B.card ≤ d) ↔
      (∃ (start len : ℕ), len ≤ t ∧
        (∀ x ∈ A, ∃ j < len, x.1 = (start + j) % t) ∧ len ≤ A.card + d) := by
  constructor
  · rintro ⟨B, hI, hB⟩
    obtain ⟨start, len, hlen, hmem⟩ := (isCyclicInterval_iff_arc ht (A ∪ B)).1 hI
    refine ⟨start, len, hlen, ?_, ?_⟩
    · intro x hx
      exact (hmem x).1 (Finset.mem_union_left B hx)
    · have heq : arcFinset t start len ht = A ∪ B := by
        ext x
        rw [mem_arcFinset ht, hmem x]
      have hcard_len : len = (A ∪ B).card := by
        rw [← heq, card_arcFinset ht hlen]
      have hcard_le : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      omega
  · rintro ⟨start, len, hlen, hcov, hle⟩
    have hsub : A ⊆ arcFinset t start len ht := fun x hx =>
      (mem_arcFinset ht x).2 (hcov x hx)
    refine ⟨arcFinset t start len ht \ A, ?_, ?_⟩
    · have hunion_eq : A ∪ (arcFinset t start len ht \ A) = arcFinset t start len ht := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hx | ⟨hx, _⟩)
          · exact hsub hx
          · exact hx
        · intro hx
          by_cases hxa : x ∈ A
          · exact Or.inl hxa
          · exact Or.inr ⟨hx, hxa⟩
      rw [hunion_eq]
      exact (isCyclicInterval_iff_arc ht _).2 ⟨start, len, hlen, mem_arcFinset ht⟩
    · have hdisj : Disjoint (arcFinset t start len ht \ A) A :=
        Finset.disjoint_left.2 fun _ hx1 hx2 => (Finset.mem_sdiff.1 hx1).2 hx2
      have hunion : (arcFinset t start len ht \ A) ∪ A = arcFinset t start len ht := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · exact hsub hx
        · intro hx
          by_cases hxa : x ∈ A
          · exact Or.inr hxa
          · exact Or.inl ⟨hx, hxa⟩
      have hcard_add : (arcFinset t start len ht \ A).card + A.card =
          (arcFinset t start len ht).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [card_arcFinset ht hlen] at hcard_add
      omega

end CyclicDeficiency
