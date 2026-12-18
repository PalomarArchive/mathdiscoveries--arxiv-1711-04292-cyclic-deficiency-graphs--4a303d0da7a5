/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CyclicDeficiency

/-!
# Palomar Solution: arXiv:1711.04292v1 Conjecture 5.4 (`def_c(G) ≤ |V(G)|`) is false

Re-exports the definitions of `CyclicDeficiency/Defs.lean` and the twenty proved theorems
matching `Challenge.lean` and `comparator.json`:
1. `CyclicDeficiency.not_cyclic_deficiency_le_card_vertices`
2. `CyclicDeficiency.not_cyclic_deficiency_ternaryTreeApex`
3. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_ge`
4. `CyclicDeficiency.not_cyclic_deficiency_ternaryTreeApex_eight`
5. `CyclicDeficiency.cyclicDeficiencyLe_of_deficiencyLe`
6. `CyclicDeficiency.not_deficiency_ternaryTreeApex`
7. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_ratio`
8. `CyclicDeficiency.isCyclicInterval_iff_arc`
9. `CyclicDeficiency.cyclicDeficiencyLe_iff_addLe`
10. `CyclicDeficiency.degree_le_arc_len`
11. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_one`
12. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le`
13. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le_linear`
14. `CyclicDeficiency.cyclicDeficiencySet_add_le_iff_arc`
15. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_upper`
16. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_upper_nat`
17. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_exact_linear`
18. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_le_nVerts_of_le_five`
19. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_sandwich`
20. `CyclicDeficiency.cyclic_deficiency_ternaryTreeApex_tendsto`
-/
