# Medvedev logic and structural completeness

Research notes, 14 December 2026. Uniqueness among structurally complete intermediate logics with the disjunction property is unresolved in these notes. All results involving a strictly weaker candidate are conditional unless an explicit example is given. No new proof of the existence of such a candidate is claimed.

## A fixed eight-point valuation

Start with **ml-eight-points**. Theorem 1 uses a fixed pair of generators in a 38-element Heyting algebra. For each Medvedev theorem in the two-colour family (1), the problem is to find a binary H-unifier fixing this pair on evaluation. Theorem 3 solves every case obtained by deleting one of the four minimal points. Proposition 4 explains why a smaller test with seven points asks for a dense inverse. Propositions 5 and 6 classify the two possible eight-point shapes under their stated hypotheses. The second has a 42-element upset algebra. The eight points here belong to one finite poset. They play a different role from the eight simplex vertices of **ml-eight-vertices**.

The reduction uses the hypotheses, construction and product closure in **friedman41-followup-review**, especially the argument for equation (26). The proof of the deletion theorem uses the all-positive case of **ml-eight-vertices** and the no-defect case of **ml-simplex-lifting**. The explicit maps for the partial cases do not yet give one map on all eight points.

**ml-simplex-lifting** gives a separate route to a finite test. Theorem 1 decides whether a substitution can realize every dense valuation and every regular parameter on the same finite simplex. Lemma 7 transfers the resulting arrays to products of two canonical cones by counting changes in finite truth vectors. Theorem 9 gives right tests in just two output letters. Theorem 10 gives a finite obstruction independent of the unifier, for a given separator in the family. Theorem 13 settles the first level. Propositions 14 and 15 separate lifting from a uniform inverse. The eight-point argument avoids Ramsey bounds by using the two specific columns of the earlier encoding.

## One fixed letter, binary unification and scalar iteration

Start with **ml-fixed-letter**. Theorem 1 gives two equivalent tests for equality with Medvedev logic. The shorter one asks whether every binary Medvedev theorem F(p,q) has an H-unifier fixing p whose second image assumes both Boolean values when p is true. A conclusion refutable on two vertices tests this. If the first image may be any formula on one variable, three vertices suffice. Both sizes are optimal. Corollary 4 gives a uniform translation for arbitrary inputs. The remaining issue is how to retain one free letter using the assumption of Medvedev validity.

**ml-binary-nullary** studies the full order of unifiers. Theorem 1 gives a binary Medvedev theorem with nullary unification under strict inclusion. Theorem 7 reduces theoremhood to the existence of a maximal unifier uniformly in the candidate logic. Section 9 shows why allowing formulas outside Medvedev logic changes the question, with a binary example having a smallest countermodel on five vertices. Theorem 8 gives a second one-versus-two variable bound, this time for the same formulas used to study nullary unification. The restriction counts variables in the first image, leaving the second image unrestricted. Section 11 distinguishes finite from simultaneous omission of a fixed sequence of right formulas.

**ml-scalar-tree** gives the strongest scalar iteration bound in this collection. Under strict inclusion, with k fixed regular parameters and k at least three, the worst time to reach H is between 2^k − 2 and 2^k, even for an inflationary substitution repeated unchanged. The normalized worst time therefore tends to one. It tends to zero under equality. The note uses the upper bound of **ml-iteration**. The earlier lower bounds in **ml-growth** and **ml-half** explain the role of extra colours in the construction.

The fixed-letter criterion and the binary unification arguments use the dense and regular reduction from **friedman41-followup-review**. Its section on one dense proposition and one regular proposition contains equation (26) and the decoding theorem. These dependencies are part of the research notes and have not been independently formalized.

## Local tests, closed sets and exact parallel iteration

**ml-limit-point** gives one computable binary prime theory at which a neighbourhood of agreement would suffice for uniqueness. The neighbourhoods have a linear implication-depth bound. This refines the earlier local criterion in the review. The product argument yields independent multiplicative tests. The final proposition explains why a finite recursive descent valid on all intuitionistic models cannot provide a counterexample.

**ml-hyperspace** then uses the same tests to describe the ordered space of idempotents. Under strict inclusion, Theorem 1 encodes every closed set of prime theories in any fixed finite alphabet by binary Medvedev theorems. Proposition 5 describes the complete lattice of idempotents without assuming strict inclusion. Theorem 8 constructs a single clopen interpretation that realizes every finite labelled directed graph, including cycles. Its modal operator uses a change of bottom, so ordinary substitution closure does not transfer to it automatically.

**ml-parallel-exact** is a separate consequence of the multiplicative tests. Under strict inclusion the optimal number of iterations for two varying letters and k fixed regular parameters is exactly 2^k + 1. Both components are Medvedev theorems and the substitution is inflationary. For the constructed example the last failing stage requires exactly 2^k disjoint pairs of Boolean assignments sharing a true bit within each pair. The same substitution works through all stages at fixed k. Its definition varies with k.

These conclusions leave open the central question of whether the local neighbourhood condition follows from structural completeness and disjunction, or whether a strictly weaker logic can be constructed.

## The countable rule

**ml-omega-rule** gives the earlier sequence of rules. Theorem 1 reduces uniqueness to compactness of admissibility for a decreasing sequence of Medvedev theorems in two letters. Theorem 4 constructs the sequence under strict inclusion and determines the exact support for each of its finite stages. Theorem 5 gives independent two-letter Medvedev theorems over the candidate logic. Theorem 6 maps one cone of the two-generator prime-filter space onto the countable Boolean cube. These filters are ordinary lattice filters. Substitution closure of the filters is not asserted.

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
