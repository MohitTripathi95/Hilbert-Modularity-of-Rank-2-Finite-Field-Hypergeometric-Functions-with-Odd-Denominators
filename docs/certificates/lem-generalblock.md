# Certification: lem:generalblock

Source: author's original LaTeX, dated 1 November 2026, lines 603–630;
SHA-256 of source file: ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee.
The source was inspected directly without publishing it.

Verified proof commit: 83f71cca482666275b6e98753e4b4a7d124240d3.
CI run: 47586093937; build job and separate clean-runner independent-replay
job both succeeded (8931 build jobs, 30 audited declarations each).
Lean/Mathlib v4.34.0, pinned manifest. The transitive axioms of
PaperIII.generalblock_complete_path are exactly propext, Classical.choice,
Quot.sound in both runs.

## Correspondence audit

- The manuscript defines a path by removing complete prime-power blocks,
  with a remaining odd terminal block and reduced numerator representatives.
  The Lean path is indexed from zero: edge j corresponds to source edge j+1.
  hblock and htransport are precisely the denominator identity and the
  displayed transport congruence; hcop, hexp, hprime and hodd are consequences
  of the stipulated complete-block construction. hrange encodes the
  reduced representatives (the datum depends on the representatives modulo
  integers); hprim is the starting coprimality assumption.
- BlockEquivalent gives integer-over-prime-power differences for the two
  ordered upper parameters. This witnesses componentwise equivalence for
  the unordered pairs; both lower entries are fixed at 1 so their
  differences are zero. blockEquivalent_of_transport chooses the actual
  removed exponent.
- The vertex coprimality conclusion is the manuscript's primitivity.
  SymmetricGeneric checks both upper classes in Q/Z against zero, the
  common lower class. This is exactly genericity for this symmetric datum.
- EulerExactDenominators verifies the three rational differences d-b, b-c,
  and a_HG-d individually. EulerIrr gives the literal lcm equality in the
  manuscript's proof of the numerical GPRV condition.
- existsUnique_transported_numerator proves the reduced representative
  exists uniquely under the complete-block assumptions. The combined
  generalblock_complete_path proves all vertex and edge conclusions for
  the prescribed path. The lemma is a numerical datum statement, not
  a construction of motives or a proof of the cited GPRV realization
  theorem; those external results remain separate obligations.
- No additional mathematical hypothesis beyond the prescribed path and
  canonical representatives is needed. The path interface does not assert
  existence of an arbitrary ordered factorization of N, which is not
  a conclusion of this lemma.

Certification is for the original manuscript lemma only; no other
statement is certified by this record. The count of 82 is an inventory
of environments, including restatements and examples.
