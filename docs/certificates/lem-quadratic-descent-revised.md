# Revised Lemma 2.10 — elementary abelian descent

Source labels `lem:residual-quadratic-descent` and `lem:quadratic-descent`. Checked the December 20 private manuscript, lines 743–754, SHA-256 deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f.

## Checked results

[Run 7](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51840896175) at d0e57571a720512bdd1a59876378776e48656b45, jobs 160271163076 and 160271163136. Both independently checked the following names with Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and only propext, Classical.choice and Quot.sound.

- PaperIII.Revised210.recover
- PaperIII.Revised210.descent
- PaperIII.Revised210.sign_continuous
- PaperIII.ActualEdgeFieldEquality.actual_edge_field_eq
- PaperIII.RevisedElementaryDescent.continuous_character_of_matrix_twist

## Correspondence audit

Apply descent with G the absolute Galois group of D and H the normal subgroup for L. The finite Galois quotient identifies with B by restriction. The only quotient law used is q² = 1. The general result allows an arbitrary coefficient field and finite dimension, so in particular the stated coefficient fields are covered. Irreducibility is imposed upstairs only for r. Both group-algebra modules are assumed semisimple upstairs.

The common graded module N represents isomorphic semisimplifications. Grading.split replaces a module by a submodule times its quotient. Starting with a composition series, split off the last simple quotient, then split the preceding submodule inside the remaining product with zero in the factors already removed. At each step the quotient retains those earlier factors by the natural product isomorphism. Induction gives the finite product of successive factors. Grading.finish allows its identification with the chosen common N, including reordering. Thus the two Grading witnesses express the manuscript hypothesis without requiring the original restrictions to be isomorphic as an input. This translation from the conventional filtration definition is the mathematical correspondence argument. Lean verifies recovery for every such grading, even if the factors are not simple.

The checked normal restriction theorem supplies semisimplicity on H. Recovery splits the successive extensions there. The resulting restricted equivalence enters the checked Hom-space argument, yielding a linear equivalence e from W to V and a quotient character η with values ±1. The displayed identity r(g)e = η(g)e s(g) is equivalent to e s(g) = η(g)r(g)e since η² = 1. This is precisely the asserted twist. On the finite discrete quotient the character is continuous.

For the final sentence, actual_edge_field_eq proves the equality inside the chosen algebraic closure for every divisor greater than two, hence every odd prime divisor. It uses the quadratic degree and the nonreal primitive root. The absolute Galois specialization and the interpretation of the graded module above are source correspondence checks of the general Lean statements.
