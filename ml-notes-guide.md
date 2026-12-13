# Medvedev logic and structural completeness

Research notes, 13 December 2026. Uniqueness among structurally complete intermediate logics with the disjunction property is unresolved in these notes. All results involving a strictly weaker candidate are conditional unless an explicit example is given. No new proof of the existence of such a candidate is claimed.

## Start with the countable rule

**ml-omega-rule** is the recommended entry point. Theorem 1 reduces uniqueness to compactness of admissibility for a decreasing sequence of Medvedev theorems in two letters. Theorem 4 constructs the sequence under strict inclusion and determines the exact support for each of its finite stages. Theorem 5 gives independent two-letter Medvedev theorems over the candidate logic. Theorem 6 maps one cone of the two-generator prime-filter space onto the countable Boolean cube. These filters are ordinary lattice filters. Substitution closure of the filters is not asserted.

The countable rule has the same unifiers as its conclusion. At every finite stage a witness missing the conclusion would require a larger number of Boolean assignments. Compactness of prime filters supplies a point meeting the infinitely many conditions, while every individual substitution on the two letters has a finite input alphabet. A proof of the restricted compactness property from ordinary structural completeness and disjunction is still missing.

## The finite constructions

1. **ml-one-step** gives the repeatable operation used in the countable rule. Theorem 3 describes all supports, Theorem 4 gives both optimal disjunction widths, and Theorem 6 gives the exact minimum number of letters shared by the substitution images for the unary conclusion. Theorem 7 proves a twofold ambiguity of the marker at minimum support. Width counts bottom as one here. The weight used in ml-right-antecedents counts it as zero.
2. **ml-width-arity** proves the exact minimum input count at simultaneous minimum widths for the unary construction, with the specified fixed base of width two and one-way premises. Section 2 also gives the exceptional lower bound at depth one.
3. **ml-six-assignments** proves the exact six-assignment threshold and three forced row types for the specific implication Ψ in the review. The last section derives the complete sets of possible finite minima under strict inclusion. They start at three for the unary conclusion and four for the regular two-colour conclusion.
4. **ml-one-assignment** excludes a singleton assignment class on either pure side of the regular two-colour conclusion. It gives a nine-vertex realization for an unmarked single row, and covers permutation matrices under the assumptions in Theorem 3 and Corollary 4.
5. **ml-eight-vertices** presents the eight-vertex result and sharpness already in the review, counts the compatible ordered profiles, and derives forced edge signs when common input bits may be chosen independently on individual cross-colour edges. The all-positive bound is an earlier result.
6. **ml-assignment** gives the independent-set lemma used in the preceding proofs and a different construction with thresholds given by two edges and two disjoint edges.

## Exact lifting and the substitution bound

**ml-right-antecedents** extends the joint proof. Theorem 1 allows every right formula as the antecedent of an implication in the class evaluated exactly at all teams. Lemma 2 gives the finite product decomposition and Lemmas 3–4 explain how to lift all the required tests. Propositions 6 and 7 exclude two kinds of existential definitions of the extra hypothesis (p → q) → q on a fixed simplex. They leave open the possibility of changing the simplex and its original letters.

In Sections 8–10, μ_H(A) is the least weight of a formula equivalent in H to some unproved instance of A. Theorem 9 shows that the existence of any uniform finite upper bound on these numbers is equivalent to H = ML. Theorem 10 computes this minimum exactly for disjunctions under disjoint regular guards. Corollary 11 extends the calculation to arbitrary contexts of classically valid inputs. Under strict inclusion the family of formulas with exact weight 2^k varies with k. There is no single formula with infinite minimum in the argument.

## Simultaneous finite realization

1. **ml-joint-transfer** gives the central simultaneous construction. Theorem 2 combines the two valuations. Lemma 3 and Corollary 4 add restrictions by regular guards at every team. Theorem 7 realizes two partial operation tables on the same simplex. Theorem 8 reduces unrestricted agreement to admitting one additional hypothesis, (p → q) → q, alongside the specified family of conditions. Lemma 10 and Theorem 11 give an alternative with one unrestricted letter and one regular parameter. Lemma 12 and Corollary 13 characterize the remaining violations in that construction. The two valuations need not agree at all intermediate teams.
2. **ml-shared-clause** gives the operation tables and proves that if any candidate differs from Medvedev logic, the least possible ordinary implication depth of a separating formula for that candidate is exactly three. Sections 7 and 8 keep all the auxiliary conditions when either one of two shared clauses is deleted.
3. **ml-nested-blocks** and **ml-marked-teams** supply the two finite simplex constructions used by the joint proof. The first gives simultaneous agreement through ordinary implication depth two. The second allows arbitrary implication depth with only positive disjunctions outside right coefficients, with an extension for detectable overlaps.
4. **ml-double-products** gives a further exclusion test for counterexamples built from finite products of one frame. **ml-implication-game** treats simultaneous substitution choices, a closed-set criterion and finite modifications of large teams. **ml-cantor-maps** now includes the upper Vietoris representation, a counterexample to using arbitrary open valuations, and agreement on finite sets separated by the split decisions.

The finite deletion check was run independently on all 245,408 choices of a persistent letter and an inside vertex set on labelled simplices of sizes one through five. It checks the equivalence in Lemma 10 only. The mathematical proof of that equivalence applies to every finite size.

## Earlier results

1. **ml-nullary** gives the main unification argument. Theorem 7 is conditional on strict inclusion. Corollary 8 describes a finitely presented algebra. Theorem 9 treats a specified input formula. Corollary 10 records the exact remaining condition. Theorem 11 proves nullary ordinary and exact unification even for Medvedev logic itself, using a formula outside that logic. In particular, removing the Medvedev validity assumption from Corollary 10 would invalidate the criterion.
2. **ml-product-candidates** studies counterexamples. Theorem 1 gives an exact test with one diagram rule for a specified family of finite products. Theorem 2 excludes diagrams with selected joins under a finite condition. Theorem 4 describes a search for an infinite sequence of frames. The search is exhaustive for candidates with the finite model property. Unbounded finite sequences by themselves would not suffice.
3. **ml-split-clopen** gives two formulations without a finite model hypothesis. The first uses a valuation on clopen subsets of Cantor space. The second uses a monotone function on a binary tree. The remaining construction would need a second solution of the displayed equations. **ml-cantor-maps** gives a single family of homeomorphisms independent of the logic. It orders solutions by truth sets on one letter.
4. **ml-injective-unifiers** develops the valuation argument leading to ml-nullary. It also proves rigidity for injective substitutions of finite support.
5. **ml-guard-back** and **ml-localization** should be read together. The full interval of prime theories between a candidate and Medvedev logic would fail the Esakia property under strict inclusion. Its idempotent subspace always has that property.
6. **ml-fibre-cubes**, **ml-iteration**, **ml-overlap-lemma**, **ml-common-colour**, and **friedman41-followup-review** provide the main earlier arguments referenced in this group. The review is background material and contains several intermediate questions subsequently narrowed in the shorter notes.

The PDF and TeX files come in pairs, and each source compiles independently. The notes are working manuscripts. The arguments have not undergone external peer review or proof-assistant verification.
