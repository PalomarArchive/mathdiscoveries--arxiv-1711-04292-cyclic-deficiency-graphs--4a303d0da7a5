/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CyclicDeficiency

/-!
# Axiom verification (`CyclicDeficiency.Verify`)

Queries the twenty explicitly listed theorems compared in `comparator.json` via `#print axioms`.
The kernel gate reads the printed axiom lists and fails on anything beyond `propext`,
`Classical.choice`, `Quot.sound`. Other declarations (including `CyclicDeficiency/Sanity.lean`,
public definitions, and compiler-generated auxiliary theorems such as `*.eq_1`) are not separately
queried here.
-/

#print axioms CyclicDeficiency.not_cyclic_deficiency_le_card_vertices
#print axioms CyclicDeficiency.not_cyclic_deficiency_ternaryTreeApex
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_ge
#print axioms CyclicDeficiency.not_cyclic_deficiency_ternaryTreeApex_eight
#print axioms CyclicDeficiency.cyclicDeficiencyLe_of_deficiencyLe
#print axioms CyclicDeficiency.not_deficiency_ternaryTreeApex
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_ratio
#print axioms CyclicDeficiency.isCyclicInterval_iff_arc
#print axioms CyclicDeficiency.cyclicDeficiencyLe_iff_addLe
#print axioms CyclicDeficiency.degree_le_arc_len
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_one
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le_linear
#print axioms CyclicDeficiency.cyclicDeficiencySet_add_le_iff_arc
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_upper
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_upper_nat
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_linear
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le_nVerts_of_le_five
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_sandwich
#print axioms CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_tendsto
