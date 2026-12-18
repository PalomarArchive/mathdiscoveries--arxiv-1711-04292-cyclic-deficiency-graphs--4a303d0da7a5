module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CyclicDeficiency.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Common

/-!
# Ordinary deficiency bounds cyclic deficiency

`def(G) ≤ d` (`DeficiencyLe`: adding at most `d` pendant edges gives an interval colorable graph)
implies `def_c(G) ≤ d` (`CyclicDeficiencyLe`). Given the interval coloring `β` of
`addPendants G p`, take `t` larger than every color, color `G` by `β mod t`, and at each vertex `v`
take the arc that starts at the least color at `v` and has length the number of colors at `v`
(including the `p v` pendant colors). Its length is at most `deg v + p v`, so the total excess is
at most `∑ p v ≤ d`. Hence `def(G_h) > |V(G_h)|` for every `h ≥ 8`.
-/

@[expose] public section

namespace CyclicDeficiency

/-- In `addPendants G p`, two original vertices are adjacent iff they are adjacent in `G`. -/
private theorem addPendants_adj_inl_inl {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ) (u v : Fin n) :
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
private theorem addPendants_adj_inl_inr {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ) (u : Fin n)
    (w : (v : Fin n) × Fin (p v)) :
    (addPendants G p).Adj (Sum.inl u) (Sum.inr w) ↔ u = w.1 := by
  change Sum.inl u ≠ Sum.inr w ∧ (u = w.1 ∨ False) ↔ u = w.1
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.elim
  · intro h
    exact ⟨Sum.inl_ne_inr, Or.inl h⟩

/-- The colors at the original vertex `v` of `addPendants G p` under `β`. -/
private def pendantColors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Fin n → ℕ)
    (β : Sym2 (Fin n ⊕ ((v : Fin n) × Fin (p v))) → ℕ) (v : Fin n) : Finset ℕ :=
  (G.neighborFinset v).image (fun u => β s(Sum.inl v, Sum.inl u)) ∪
    Finset.univ.image (fun i : Fin (p v) => β s(Sum.inl v, Sum.inr ⟨v, i⟩))

private theorem mem_pendantColors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → ℕ) (β : Sym2 (Fin n ⊕ ((v : Fin n) × Fin (p v))) → ℕ) (v : Fin n) (c : ℕ) :
    c ∈ pendantColors G p β v ↔
      ∃ w, (addPendants G p).Adj (Sum.inl v) w ∧ β s(Sum.inl v, w) = c := by
  rw [pendantColors, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨i, -, rfl⟩)
    · exact ⟨Sum.inl u, (addPendants_adj_inl_inl G p v u).2 ((G.mem_neighborFinset v u).1 hu),
        rfl⟩
    · exact ⟨Sum.inr ⟨v, i⟩, (addPendants_adj_inl_inr G p v ⟨v, i⟩).2 rfl, rfl⟩
  · rintro ⟨w | ⟨x, i⟩, hw, rfl⟩
    · exact Or.inl ⟨w, (G.mem_neighborFinset v w).2 ((addPendants_adj_inl_inl G p v w).1 hw),
        rfl⟩
    · obtain rfl : v = x := (addPendants_adj_inl_inr G p v ⟨x, i⟩).1 hw
      exact Or.inr ⟨i, Finset.mem_univ _, rfl⟩

/-- At most `deg v + p v` colors meet at `v`. -/
private theorem card_pendantColors_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n → ℕ) (β : Sym2 (Fin n ⊕ ((v : Fin n) × Fin (p v))) → ℕ) (v : Fin n) :
    (pendantColors G p β v).card ≤ G.degree v + p v := by
  unfold pendantColors
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans (le_of_eq (G.card_neighborFinset_eq_degree v))
  · exact Finset.card_image_le.trans (by simp)

/-- A finite order-connected set `S` of colors below `t` is covered by the cyclic arc of length
`|S|` starting at its least element. -/
private theorem exists_arc (S : Finset ℕ) (hS : (S : Set ℕ).OrdConnected) (t : ℕ)
    (hSt : ∀ c ∈ S, c < t) :
    ∃ start : ℕ, S.card ≤ t ∧ ∀ c ∈ S, ∃ j < S.card, c = (start + j) % t := by
  have hcard : S.card ≤ t := by
    calc S.card ≤ (Finset.range t).card :=
          Finset.card_le_card fun c hc => Finset.mem_range.2 (hSt c hc)
      _ = t := Finset.card_range t
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne, hcard, fun c hc => ?_⟩
    have hmin : S.min' hne ≤ c := S.min'_le c hc
    have hsub : Finset.Icc (S.min' hne) c ⊆ S := fun x hx =>
      Finset.mem_coe.1 (hS.out (Finset.mem_coe.2 (S.min'_mem hne)) (Finset.mem_coe.2 hc)
        (Set.mem_Icc.2 (Finset.mem_Icc.1 hx)))
    have hle : (Finset.Icc (S.min' hne) c).card ≤ S.card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    refine ⟨c - S.min' hne, by omega, ?_⟩
    rw [Nat.add_sub_of_le hmin, Nat.mod_eq_of_lt (hSt c hc)]
  · exact ⟨0, hcard, fun c hc => (hne ⟨c, hc⟩).elim⟩

/-- `def_c(G) ≤ def(G)` for every finite simple graph `G`. -/
theorem cyclicDeficiencyLe_of_deficiencyLe {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (hd : DeficiencyLe G d) : CyclicDeficiencyLe G d := by
  obtain ⟨p, hp, β, ⟨hprop, hint⟩⟩ := hd
  obtain ⟨t, ht1, hβt⟩ : ∃ t : ℕ, 1 ≤ t ∧
      ∀ a b : Fin n ⊕ ((v : Fin n) × Fin (p v)), β s(a, b) < t :=
    ⟨Finset.univ.sup (fun e : (Fin n ⊕ ((v : Fin n) × Fin (p v))) ×
        (Fin n ⊕ ((v : Fin n) × Fin (p v))) => β s(e.1, e.2)) + 1, Nat.succ_pos _,
      fun a b => Nat.lt_succ_of_le (Finset.le_sup (f := fun e : (Fin n ⊕ ((v : Fin n) ×
        Fin (p v))) × (Fin n ⊕ ((v : Fin n) × Fin (p v))) => β s(e.1, e.2))
        (Finset.mem_univ (a, b)))⟩
  have harc : ∀ v : Fin n, ∃ st : ℕ, (pendantColors G p β v).card ≤ t ∧
      ∀ c ∈ pendantColors G p β v, ∃ j < (pendantColors G p β v).card, c = (st + j) % t := by
    intro v
    refine exists_arc _ ?_ t ?_
    · have hset : ((pendantColors G p β v : Finset ℕ) : Set ℕ) =
          {c | ∃ w, (addPendants G p).Adj (Sum.inl v) w ∧ β s(Sum.inl v, w) = c} := by
        ext c
        rw [Finset.mem_coe, Set.mem_ofPred_eq]
        exact mem_pendantColors G p β v c
      rw [hset]
      exact hint (Sum.inl v)
    · intro c hc
      obtain ⟨w, -, rfl⟩ := (mem_pendantColors G p β v c).1 hc
      exact hβt _ _
  choose start hstart using harc
  refine ⟨t, ht1, fun e => ⟨β (e.map Sum.inl) % t, Nat.mod_lt _ (by omega)⟩, ?_,
    start, fun v => (pendantColors G p β v).card, fun v => (hstart v).1, ?_, ?_⟩
  · intro u v w huv huw hvw heq
    have h1 : β s(Sum.inl u, Sum.inl v) % t = β s(Sum.inl u, Sum.inl w) % t :=
      congrArg Fin.val heq
    rw [Nat.mod_eq_of_lt (hβt _ _), Nat.mod_eq_of_lt (hβt _ _)] at h1
    exact hprop (Sum.inl u) (Sum.inl v) (Sum.inl w) ((addPendants_adj_inl_inl G p u v).2 huv)
      ((addPendants_adj_inl_inl G p u w).2 huw) (fun e => hvw (Sum.inl_injective e)) h1
  · intro v u hvu
    have hc : β s(Sum.inl v, Sum.inl u) ∈ pendantColors G p β v :=
      (mem_pendantColors G p β v _).2 ⟨Sum.inl u, (addPendants_adj_inl_inl G p v u).2 hvu, rfl⟩
    obtain ⟨j, hj, hjc⟩ := (hstart v).2 _ hc
    refine ⟨j, hj, ?_⟩
    show β s(Sum.inl v, Sum.inl u) % t = (start v + j) % t
    rw [Nat.mod_eq_of_lt (hβt _ _)]
    exact hjc
  · refine le_trans (Finset.sum_le_sum fun v _ => ?_) hp
    show (pendantColors G p β v).card - G.degree v ≤ p v
    have := card_pendantColors_le G p β v
    omega

/-- For every `h ≥ 8`, `def(G_h) > |V(G_h)|`. -/
theorem not_deficiency_ternaryTreeApex (h : ℕ) (hh : 8 ≤ h) :
    ¬ DeficiencyLe (ternaryTreeApex h) (nVerts h) := fun hd =>
  not_cyclic_deficiency_ternaryTreeApex h hh (cyclicDeficiencyLe_of_deficiencyLe _ _ hd)

end CyclicDeficiency
