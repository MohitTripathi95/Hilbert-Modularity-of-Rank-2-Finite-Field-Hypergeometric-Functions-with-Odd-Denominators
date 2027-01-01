# Active statement: Integral Euler congruence

**Source label:** prop:Euler-direct-congruence (Paper III).
**Status:** Active; not certified.

Previous statement lem:generalblock is certified; see
[its correspondence audit](certificates/lem-generalblock.md).
Only this proposition and its necessary dependencies are active.

## Checklist

- Recover exact hypotheses and conclusion from the original November 1 LaTeX.
- Verify character transport in the actual cyclotomic coefficient ring.
- Check integral Euler-sum definition, zero extension and ratio form.
- Establish exact Gauss/Jacobi normalization and comparison with the actual
  finite-field hypergeometric functions and residual representations as required
  by the source; do not count abstract interfaces as certification.
- Compile, audit all transitive axioms, review correspondence, independently replay.
- Update the register only after all checks pass.

Existing CharacterReduction.lean and EulerCongruence.lean are verified
components, not a full proof of this proposition. Baseline Lean/Mathlib
v4.34.0. Consult supplied AxiomProver archive selectively, checking
transitive dependencies.

## Source-grounded campaign

The original November 1 LaTeX (SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee) was inspected directly at lines 664–947. The proposition requires all three conclusions: exact effective GPRV normalization, integral complete-block congruence, and residual semisimplification over F_N. Its five steps are actual Euler exponents and sum, Fourier expansion over every character, exact Gauss/Jacobi factors and motivic normalization, integral reduction, then Frobenius comparison/Chebotarev/Brauer–Nesbitt. No reduction of 1/(1-q) is allowed.

ActualEuler.lean introduces genuine Mathlib MulChar sums, a ratio/three-factor identity, and a prime-ideal congruence in the ring of integers of a common number field. It reuses audited pointwise lemmas and derives the residue characteristic from ideal membership. The source/target characters are related by an actual power in the character group. Proofs are candidates until CI and audit complete. The actual residue-character construction/embedding, GPRV normalization (including special Fourier indices and motivic factors), and Galois comparison remain open. The supplied AxiomProver EulerSum.lean and FiniteField.lean were inspected; their algebraic identity and generator formulas guide subsequent work, but no admitted literature inputs are imported. This is not certification of the proposition.

## Parallel proof campaign

Run 47589298437 verified the 39 existing declarations in both full builds (8932 jobs each). The active proposition remains uncertified. On user authorization, independent proof components are now developed and tested concurrently: Step 2 EulerFourier (actual Fourier coefficient calculation and inversion conditional on full orthogonality), Step 3 GaussNormalization (reflection, product-trivial case, signs, and factor assembly), Step 5 ResidualComparison (rank-two determinant and conjugacy coverage). All three use the pinned Mathlib; no new axioms or admissions. The matrix workflow runs all three independent jobs with fail-fast disabled, then full build and clean independent replay only when all pass. These candidates still need CI. Full orthogonality via the selected generator, uniform GPRV Jacobi identity and motivic factors, actual residue-character identification, GPRV Frobenius trace comparison, Chebotarev and Brauer--Nesbitt remain open. The next manuscript statement remains locked until full certification.

## Parallel run 47590496087 — repair

GaussNormalization and ResidualComparison independently compiled and passed all six and five respective axiom audits. Combined with the 39 declarations audited in run 47589298437, this establishes 50 audited declarations across successful checkpoints. The Fourier job failed on inverse-character rewriting and missing DecidableEq in the orthogonality hypothesis, with a consequent unresolved inversion goal. The repair uses an explicitly instantiated inverse-character identity, a DecidableEq F argument, and distribution over the finite-sum indicator. The successful modules are unchanged. All four Fourier declarations and the integrated build/replay remain pending. The orthogonality premise, uniform GPRV identities and arithmetic density/semisimplification obligations remain open; no manuscript certification is added.

## Four concurrent campaigns

Run 47591058789 verified all 54 declarations, both full 8935-job builds, and all three independent component jobs. The active proposition remains uncertified. The original manuscript lines 664–947 were reopened and reviewed for this deployment; the uploaded AxiomProver FiniteField.lean and CyclotomicResidue.lean were also inspected. Four isolated matrix jobs now develop A (finite-field duality orthogonality and generator enumeration), B (uniform Jacobi/Gauss identity including product-trivial case and the exact displayed Gauss expression), C (primitive cyclotomic integer roots, good-prime reduction and character orders), and D (actual rank-two characteristic-polynomial comparison given coverage of the joint finite residual image). There are 21 new declarations awaiting compilation and strict audit. No admissions introduced. The full build and independent replay are gated by all four jobs.

Remaining even if all candidates pass: combine A and B, match generator and exact GPRV equation (34), establish the actual power-residue character at each prime with consistent embedding (C currently proves existence and root reduction, not the identification), prove the motivic norm/twist comparison, construct the actual residual representations and apply arithmetic Chebotarev and Brauer--Nesbitt. D is a conditional finite-image comparison only, not proof of Chebotarev or Brauer--Nesbitt. Keep one active manuscript statement and preserve the previously verified checkpoints.

## Run 47593042075: partial success and repair

C passed all eight strict audits and D passed all three. Thus 65 distinct declarations have passed across successful checkpoints; the last integrated/replay checkpoint remains 54. A failed only at generator enumeration (missing decidable equality in statement); B failed on sign reassociation, group cancellation and redundant neg_div rewrite. Repair submitted for A and B only; C/D unchanged. No register change. The actual arithmetic and motivic comparisons remain open. New candidates are not certified until CI.

## Run 47593331579 and certification-directed repair

A passed all 5 audits, C all 8 and D all 3. Together with the 54 integrated audited declarations from run 47591058789 this gives 70 distinct strictly audited declarations across successful checkpoints. B failed only at UniformGPRV line 48 (redundant ring after successful rewriting). Removed that tactic. Added NormalizationIntegration.lean to discharge the explicit Fourier orthogonality hypothesis and derive the primitive odd-order case. Added PowerResidueConstruction.lean with a genuine root-reduction isomorphism and positive power-residue lift adapted from AxiomProver NumberTheory/PowerResidue.lean. Both new modules have independent jobs; combined CI and replay remain mandatory. 12 new declarations are candidates.

Direct source inspection of the original November 1 LaTeX (SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee), proposition lines 664–947, confirms the three conclusions: exact equation (34) normalization, integral congruence, and isomorphism of residual semisimplifications over F_N. No certification yet. The supplied archive's RepresentationTheory/FrobeniusSemisimpleDetection.lean explicitly has a sorry in frobenius_semisimple_detection and its theorem is characteristic zero, not the required positive-characteristic comparison. It is not a permissible proof of Step 5. Actual GPRV Theorem 8.15 realization/trace comparison, coefficient-prime alignment, finite exceptional set and arithmetic Chebotarev, and positive-characteristic Brauer--Nesbitt remain to be established without admissions. New proof candidates must be built and audited, and the exact generator indexing/normalization and character construction must be checked against the source before certification. The register is unchanged.

## User-authorized parallel lemma campaign

The user explicitly requests parallel development of all remaining 30 lemmas; the single-statement policy is superseded for this campaign. See [dependency analysis](lemma-dependencies.md) and [machine-readable queue](lemma-campaign.json). Proposition 19 remains open; run 47593734585 passed A, B, C, D and AB-integration (77 distinct audited declarations across checkpoints) but failed two coercion elaborations in PowerResidueConstruction. Both have candidate repairs. Five new proof modules with 28 declarations are submitted for parallel compilation and audit. Other lemma entries have explicit prerequisites, not fake proofs. No register entry changed.

## Run 47595268059

Eight of eleven isolated jobs passed, including new duality (4), monodromy (11) and oddness (5) declarations. Total 97 distinct audited declarations across checkpoints; integrated replay remains at 54. Repair candidates submitted for the two parameter errors, two twist errors and one power-residue coercion error. No certification changes. The exact manuscript was not reopened in this run; work is restricted to compiler repairs of previously grounded components. Full geometric and arithmetic correspondence remains outstanding.

## Run 47598845521

Nine of eleven isolated jobs passed; LemmaParameters now passes its five audits, bringing the distinct audited checkpoint count to 102 of 115. The two remaining failed modules are LemmaTwists (two nondefinitional change tactics) and PowerResidueConstruction (one ambiguous coercion). Replaced pointwise twist proof with group power identities, cancellation with multiplicative division identity, and explicitly typed the root-to-unit-to-ring coercion. Candidates pending CI. Integrated build/replay skipped. No new manuscript certification; source correspondence remains pending. No new source-dependent statements introduced in this repair.

## Run 47603995067 — targeted repair

Nine of eleven component jobs passed, including all four of LemmaDuality (4), LemmaMonodromy (11), LemmaParameters (5) and LemmaOddness (5), yielding 102 distinct audited declarations across successful checkpoints. The integrated build/replay were skipped because LemmaTwists and PowerResidueConstruction failed. Repair finite_character_product by evaluating the monoid homomorphisms pointwise in K-units before using group power identities; explicitly rewrite MulChar.ofUnitHom_coe before changing the power-residue evaluation goal. These are proof candidates until CI passes. No new manuscript lemma is certified. The register remains 1/31 lemmas and 1/82 total entries.

## Run 47606578437 — final reported component failure

Ten of eleven component jobs passed. PowerResidueConstruction passed all ten strict axiom audits, raising the distinct audited declaration count across checkpoints to 112. LemmaTwists failed only at line 20: recursive `ext g` descended through the unit equality to an equality in K, whereas the calculation proves equality in Kˣ. Use `apply MonoidHom.ext; intro g` to stop at pointwise unit equality. No changes to theorem statement or successful components. Candidate repair awaits CI; integrated build/replay were skipped in the failed run. No manuscript register change.

## Five priority lemma lanes

At the user's explicit request, add independent certification-directed jobs for lemma register IDs 11, 15, 38, 67, 71. Original source inspected at exact ranges; see [source correspondence and open obligations](priority-five-correspondence.md). Twenty-four new declarations are proof candidates, not certified manuscript lemmas. Preserve all eleven existing component jobs; integrated build and replay require all sixteen to pass. The previous finite-character repair run remains separate and is not cancelled by this commit. No change to certification register.

## Runs 47606930951 and 47607466258 — priority repairs

The prior checkpoint at 04ce7f1 passed all 11 components, full build and independent replay (8946 jobs each), auditing 115 declarations. The next run passed all 11 prior components and all five PriorityAdmissible declarations, for 120 distinct audited declarations. Four priority components failed; the integrated build and replay were skipped. Repair PriorityDuality by using actual exterior-power notation and explicit import; PriorityOddness by expanding rank-two determinant mapping and applying determinant to the inverse identity; PriorityUnipotent by using LinearMap.ext rather than recursive ext, supplying the basis witness, explicitly contrasting polynomial degrees, and using the simplified disjunction; PriorityBetti by simplifying bottom membership and explicit determinant mapping. These are candidates; no certification change. Preserve PriorityAdmissible unchanged. Manuscript-level correspondence gates remain open as documented.

## Nine-lemma certification-directed deployment

Run 47610898660: all sixteen components, integrated build and clean replay passed (8951 jobs each, 139 audited declarations). User authorized nine targets IDs 67, 71, 11, 42, 35, 33, 34, 59, 38. Original LaTeX reopened, SHA confirmed. Nine new module lanes with 32 declarations are submitted; total 171 submitted. All previous Lean modules remain unchanged. See [nine-lemma certification plan](nine-lemma-certification.md) for exact remaining mathematical correspondence obligations. No new manuscript certification yet. The existing 16 component jobs remain configured, with integrated build and replay gated on all 25. 

## Run 47612262643 — nine-lemma campaign repair

18/25 component jobs passed: all 16 previously verified jobs plus NearTermBCM (4 declarations) and NearTermOddness (4 declarations). 147 distinct declarations audited across successful checkpoints; full integrated build and independent replay skipped. Repair NearTermBetti's Ring.inverse coercion; NearTermDuality's scalar multiplication order and inverse determinant; NearTermFields' recurrence base case, generic base field for algebra tower instances, primitive root inversion; NearTermSchur's explicit representation type, normality conjugation and restricted action; NearTermUnipotent's vector coordinate simplification; NearTermLargeImage's redundant rewrite. NearTermDescent uses no Schur declaration at this stage, so remove its unused import to permit independent checking rather than waiting for the Schur proof. All changes are proof candidates pending CI. NearTermBCM and NearTermOddness preserved unchanged; no new certification yet.

## Statement-level certification round 1

Run 47612904971 passed all 25 component jobs, integrated build and independent replay (8960 jobs each, 171 strict audits). User requested manuscript-level certification. Source reopened at exact lines; four integrated statement candidates (42,67,71,59) deployed in independent lanes with ten audited declarations requested. See [round-one correspondence](manuscript-certification-round1.md). All prior code preserved. No register change pending CI and exact correspondence review.

## Run 47617772613 — manuscript-round repair

27/29 component jobs passed, including the manuscript-level modules 67 and 71 (two declarations each). The distinct audited count is 175, with the previous 171-declaration integrated checkpoint intact. Manuscript42 failed on DecidablePred for the nonzero-element filter and inconsistent normal forms of the product of two Gauss-sum fractions. Supply DecidableEq F (available classically, not an additional mathematical restriction) and explicitly normalize both products using div_mul_div_comm with the precise integer h. Manuscript59 failed on Bracket G G; open the Mathlib commutatorElement scope. Repair only these two Lean files. No changes to successful modules or theorem conclusions. New integrated build and replay pending; no new certified rows until final source correspondence and replay.

## Manuscript correspondence round 1 — certified

Run 47618482857 completed all 29 component jobs, integrated build and independent replay (8964 build jobs each, 181 distinct audited declarations). Original source SHA-256 confirmed and exact statements/proofs for IDs 42,59,67,71 directly audited against verified source at a857b85. Four individual certificate reports added, with explicit scope of algebraic/conditional realization formalizations. Register now 5/31 lemmas, 5/82 inventory entries. No proof changes in this certification commit. IDs 11,33,34,35,38 remain open; no certification by association.

## Second manuscript certification round

User requested all remaining five targets. At eb34f60 the register is 5/31. Submit actual determinant-line, Schur character, cyclotomic quadratic field, relative abelian field and stable-lattice oddness constructions in six component lanes (54 new declarations, 235 submitted total). See [round 2 correspondence](manuscript-certification-round2.md). Prior verification code preserved; certification-only run at eb34f60 is not cancelled. New candidates are not yet verified. No register changes in this commit.

## Round 2 repair — run 47620182610

30/35 component jobs passed; Manuscript33 passed all five audited declarations. Previous 181-declaration clean replay preserved, 186 distinct audited declarations across successful checkpoints. Five failed lanes originate from three modules. Manuscript11: use commutativity for the cross term and Mathlib Set.powersetCard.card instead of noncomputable decide. ManuscriptFields: explicitly supply the equal-minimal-polynomial proof to the power-basis generator identity, and use ambient zeta membership for powers. Manuscript38: use Matrix.map_mul with inferred parameters and explicitly require that the coefficient-ring inclusion is injective, as is intrinsic to the original stable-lattice realization; an arbitrary ring homomorphism from an integral domain to a field is not necessarily injective. This corrects an under-specified candidate hypothesis, not an additional manuscript assumption. Manuscript34 and 35 blocked by Fields, no independent errors observed. No previous certified proof changed. Register remains 5/31. Repair confirmation and final source correspondence pending.

## Round 2 repair — run 47621475124

32/35 component jobs passed. Manuscript11 (13 declarations), Manuscript33 (5), Manuscript38 (4) passed their strict axiom audits. 203 distinct declarations audited across successful checkpoints (181 + 22). Shared ManuscriptFields failed at line 210 only: IntermediateField.pow_mem uses integer exponents, while the primitive-root power witness m is natural. Explicitly cast m to ℤ and use zpow_natCast to identify the powers. This changes no statement, adds no mathematical assumption, and preserves all other Lean files. Manuscript34 and 35 were blocked by the same dependency, not independently audited. Integrated build and independent replay await successful repair; register unchanged at 5/31.

## Final statement campaign for 11, 33, 35

Run 47622004495 completed 34/35 components, only Manuscript35 failed (rational algebra instance). Explicit repair and three new final modules deployed: FinalDuality, FinalDescent, FinalFields. 15 new declarations, 250 submitted total, 38 component jobs. Source exact lines 379–403, 1814–1829, 1886–1898 reopened and hash verified. See [correspondence and pending gates](final-11-33-35.md). No new certification before strict build, replay and correspondence.

## Run 47622926298 — parallel repair

35/38 components passed, including FinalDuality (six declarations). FinalDescent failed on implicit power-card arguments, kernel membership rewrite and subgroup coercion; repair explicitly. Manuscript35 still has rational-algebra definitional equality mismatch; explicitly type both intermediate fields and increase heartbeat limit. FinalFields was blocked by Manuscript35; remove unused import so its actual tower can be checked independently. Integrated build and replay skipped. No new certification; register remains 5/31 and 5/82. Source not reopened during this compiler-only repair.

## Follow-up repair to concurrent checkpoint fea56f3

Preserve the controller's repair commit (run 47623569098). Explicitly specify F := A on every Galois restriction homomorphism in FinalDescent, use explicit kernel subtype values and specify the arguments of restriction surjectivity (subfield B, ambient Omega). In Manuscript35 replace the specialized duplicate relative-abelianity wrapper with the general intermediate-field implication over a variable base, which avoids the repeated rational-algebra instance conflict. This generalization is not itself a certificate of the actual real cyclotomic field tower: FinalFields.actual_real_edge still must pass. FinalFields already independently imports ManuscriptFields in fea56f3. No change to previously verified FinalDuality or the five certified statements. Full integrated build, replay and correspondence remain pending.

## Final 11/33/35 correspondence audit

Run 47623712829 at 89dceef: all 38 component jobs plus integrated build and independent replay successful (8973 jobs and 250 unique strictly audited declarations in each complete build). Original manuscript directly reopened, exact SHA confirmed. IDs 11 and 35 are certified after full correspondence review; register 7/31 lemmas, 7/82 inventory. ID 33 has a verified algebraically closed coefficient formulation but the general characteristic-zero coefficient descent is still open; pending review recorded separately. No proof code changed in this certification commit.

## Lemma 33 final coefficient-field candidate

After certifying 11 and 35 at 0677253, deploy actual scalar extension of rank-two matrices to AlgebraicClosure K and descent of the trivial/quadratic sign character to K. 5 new declarations, 255 total submitted, 39 component lanes. No additional assumptions on the original coefficient field beyond characteristic zero and absolute irreducibility of the restricted representation; the equality of restricted matrices is expressed in compatible bases supplied by the source isomorphism. Full verification and final cyclotomic correspondence pending. Register stays 7/31. No certified proof changed.

## Coefficient descent repair — run 47625463785

38/39 component jobs passed. CoefficientDescent.lean failed only at line 18: Matrix.map_one generated side goals i 0 = 0 and i 1 = 1, left by rfl. Discharge all rewrite goals with simp (the ring homomorphism identities map_zero and map_one). No change to the definition, theorem statement or other proofs. Integrated build and independent replay were skipped; the previous 250-declaration clean checkpoint and 7/31 certifications remain intact. Repair verification pending.

## Coefficient descent repair — run 47626947329

38/39 component jobs passed. Only error was `simp made no progress` at line 19 after the previous rewrite; blanket simplification was inappropriate for the already definitionally equal main goal. Use explicit rfl, map_zero i, map_one i alternatives on the individual goals. No statement or assumption changed. Previous 250-declaration replay and seven certifications preserved. New component audit, integrated build and independent replay pending.

## Lemma 33 certified

Exact original lines 1814–1827 and source hash checked. Run 47627602613 at 477249d: 41/41 jobs passed, full builds 8974 jobs and 255 unique audited declarations each. General characteristic-zero coefficient descent now verified; final correspondence report explains transported bases, actual quadratic cyclotomic extension, restriction kernel and finite quotient character. Register now 8/31 lemmas, 8/82 entries. No Lean code changed in this certification commit. Next: 34 and 38.

## Final 34/38 parallel campaign

8/31 certified following lemma 33. Deploy shared actual quotient/product semisimplification, final residual descent with chosen cyclotomic prime root, and final stable-lattice oddness comparison. 19 new declarations (274 total submitted), 42 parallel component jobs. Source directly inspected; detailed gates in [final-34-38.md](final-34-38.md). No additional certificates until strict audit, independent replay and correspondence. Existing proof code preserved.

## Shared semisimplification repair — run 47629759509

39/42 components passed. The three failed lanes report the same error in RankTwoSemisimplification.lean:39, where rewriting with the reverse composition-associativity theorem changed an already matching right-associated expression into a left-associated one. Remove the unnecessary reassociation and apply the symmetric form of Mathlib LinearMap.det_conj directly after rewriting by he. No theorem statements or assumptions changed. Prior 255-declaration integrated build and independent replay remain valid. Register stays 8/31 pending further verification. Roadmaps should always report certified lemma IDs and names, nearest certification candidates and their remaining gates, distinguishing verified components from certified manuscript statements.

## Matrix determinant direction repair — run 47630735949

40/42 components passed. RankTwoSemisimplification passed all nine declarations with allowed axioms only, including determinant preservation and lifting irreducibility from the associated graded. Both remaining lanes failed solely at FinalOddness.lean:18: det_toMatrix' rewrites matrix determinant to linear-map determinant, whereas the proof needs the reverse direction. Unfold matrixRep at the point of application and use the reverse equality followed by toMatrix'_toLin'. No statement or assumption changed. 264/274 declarations audited across successful checkpoints; complete build and independent replay pending. Register remains 8/31. Nearest candidates: 34 (residual quadratic descent), 38 (oddness transfer).

## Residual intertwiner repair — run 47631472886

41/42 component jobs passed. FinalOddness passed all five declarations (8937 build jobs, allowed axioms only); shared RankTwoSemisimplification remains green. FinalResidualDescent alone failed at line 81: rewriting by her h did not match because the source was a restriction represented by MonoidHom.comp and the goal used rho h.val. Specialize the verified intertwining equality to er.symm (es v), explicitly change its restriction action to rho h.val, simplify er.apply_symm_apply, then compose with hes h v and the symmetric equality. No statement, hypothesis or other proof changed. 269/274 distinct declarations audited across successful checkpoints; integrated build and independent replay pending. Official register remains 8/31. Certified IDs: 11,17,33,35,42,59,67,71. Closest: 38 (component passed, replay and correspondence pending), 34 (repair submitted). Proposed next: 9,20,32,37,46.

## Milestone 10/31 — final manuscript audits for 34 and 38

Original source reopened and SHA confirmed. Run 47632365465 at fa83288: 44/44 CI jobs, both complete builds 8977 jobs and 274 unique strictly audited declarations each. Final individual correspondence reports added for 34 and 38; official register 10/31 lemmas, 10/82 entries. Certified IDs: 11,17,33,34,35,38,42,59,67,71. Both reports state the exact conditional source implications, actual semisimplification and the standard Galois/lattice specialization correspondence. Lemma 37 and Proposition 19 remain uncertified; no prior proof changed. Proposed next priorities: 20 (stable-lattice comparison), 9 (residual trace detection), 32 (characteristic-zero promotion), 37 (common coefficient prime and edge descent after arithmetic comparison), 46 (finite-field descent). These are priorities, not certifications.

## Parallel campaign toward 15/31

Original source hash checked; deploy 25 new candidate declarations in six lanes: SharedBrauerNesbitt, IntegralLatticeComparison, ResidualTraceCampaign, CompatiblePromotion, FiniteTraceDescent, EdgeBookkeeping. All five selected lemmas have active code; dependencies and remaining gaps are explicit in [campaign-15.md](campaign-15.md). 299 declarations submitted, 48 component lanes. Certified: 11,17,33,34,35,38,42,59,67,71. Current 10/31 unchanged. Next targets 9,20,32,46,37. No declaration is certified by deployment alone.

## Five-lemma campaign repair — run 47636850968

44/48 components passed; CompatiblePromotion and EdgeBookkeeping each passed four declarations. SharedBrauerNesbitt needs the semisimple product instance: prove the two inclusion ranges are semisimple, their sum is top, and transport semisimplicity along topEquiv. IntegralLatticeComparison derives Nontrivial R from the unital coefficient embedding into a field. FiniteTraceDescent explicitly rewrites mapped numerals and changes the two injectivity goals to matrix-map form before rewriting. Three files repaired; four affected lanes including ResidualTraceCampaign. Prior 274-declaration clean full replay preserved; 282/299 audited across successful checkpoints. Register unchanged 10/31. These compiler repairs do not prove the remaining general semisimple comparison, arithmetic Chebotarev, semilinear fixed basis or Proposition 19 gates.

## Parallel campaign round 2

Prior run 47637672512 fully green: 299 audited declarations, 50/50 jobs, full builds 8983 each. Deploy four new independent/dependency-ready modules targeting full rank-two semisimple Brauer–Nesbitt and actual fixed basis/norm normalization, with comparison integrations. See [campaign-15-round2.md](campaign-15-round2.md). 333 declarations submitted, 52 component lanes; all 10 certified lemmas unchanged. Source hash verified. No confirmed mathematical error in reviewed five statements; arithmetic Chebotarev, actual GPRV Euler Frobenius, arbitrary reduction associated graded, compatible systems and final cyclic descent integration remain explicit gates. No new certifications until successful verification and exact correspondence.

Added independent EulerEdgeTraceIntegration lane for 37/19, two declarations comparing actual Euler traces at a common prime and full residual characteristic polynomials under the explicit motivic trace and coverage inputs. Updated round 2: 36 candidate declarations, 335 total, 53 component lanes. Certification remains 10/31.
