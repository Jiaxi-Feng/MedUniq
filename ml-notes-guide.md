# Medvedev logic and structural completeness

Research notes, 15 December 2026. Uniqueness among structurally complete intermediate logics with the disjunction property is unresolved in these notes. All results involving a strictly weaker candidate are conditional unless an explicit example is given. No new proof of the existence of such a candidate is claimed.

## An arbitrary upper cone and a binary test

Theorem 1 of **ml-upper-cones** extends both preceding model tests to upper cones of algebras validating H, using the same formulas. Lemma 2 replaces each symmetric pair in the marker model by a copy of the free model with one extra point. Two projections preserve the marker computation and give access to the entire free model. Lemma 3 uses structural completeness to transfer a finite list of observations in an arbitrary context.

Under strict inclusion Theorem 4 reduces membership in H to whether a prescribed substitution unifies a single binary Medvedev theorem. The input alphabet has three letters, only the first image varies with the formula being tested, and every composition of two members of the family is the same modulo H. The final corollary concerns identical action on **all** simplices. This is stronger than agreement at every preassigned finite cutoff with a different substitution for each cutoff.

## A context of arbitrary size and an exact test in four letters

**ml-context** extends the test to a product with an arbitrary additional prime-filter cone. Theorem 1 uses four external masks to distinguish two copies of each factor. The two omissions in the definition of E keep the context fixed in the countermodel, and equality of the two remaining readings makes projection possible on a simplex. Corollary 2 uses uniformity of the raw values at the maximal points of the first factor at every fixed context position.

Under strict inclusion, Theorem 5 reduces membership of any formula A in H to whether a specified four-letter substitution unifies a single fixed four-letter Medvedev theorem. It uses the effective dense two-letter translation from **friedman41-followup-review**. Corollary 6 gives two substitutions agreeing on every simplex of every size, only one of which unifies the test in H. This is conditional and concerns recognition of a specified substitution. It does not refute the existence of a different unifier.

## One varying edge

Read **ml-one-column** first for the new unifier test. Theorem 1 replaces two distinct external partners in Theorem 10 of **ml-boolean-class** by just one and keeps the conclusion at every depth. Theorem 2 allows a finite order below a simplex. Proposition 3 is the central matrix argument. Lemma 7 separates the row sets of two witnesses, so the second witness can retain several columns. Corollary 9 states the remaining unifier existence problem. The test still requires variation at fixed terminal inputs.

## Idempotent theories and a local test

Start with **ml-idempotent-logic**. For every continuous product of prime theories satisfying (1) and the algebraic assumptions of Section 1, the clopen valuations on the idempotents have logic exactly ML. Theorem 3 proves finite realization using a finite quotient by a meet congruence. Apply Theorem 6 and Corollary 7 to the translation of **ml-joint-transfer**. For the one extra clause it suffices that every maximal idempotent omission of the image of q contain the image of p. Only the latter image needs to be a disjunction of Harrop formulas in the syntactic sufficient condition. Theorem 8 shows why a fixed substitution can defeat every product. Proposition 9 separates that example's two demands with one bit.

Next read **ml-idempotent-cones**. Theorem 2 puts an entire finite family of simplex models inside the idempotents for a single product using additional marker bits. Theorem 3 tests omissions at positive occurrences of implication on just one cone. Corollary 4 distinguishes refuting the original implication from refuting the conclusion under a prescribed substitution. In the latter case the one-clause test alone would give an invalid inference under strict inclusion. Theorems 6 and 9 measure the number of additional letters when the alphabet of the free algebra is finite. Two original letters suffice to require arbitrarily many additional ones. For each n the example needs exactly n + 2 vertices and exactly the ceiling of log base two of n additional letters. These examples concern the test and are themselves refutable in ML.

Corollary 10 of **ml-idempotent-cones** also identifies the full right theory of the idempotents of the free algebra on l letters with the right theory of the one simplex on 2^l vertices. This works even for arbitrary upset valuations. The outstanding step is to prove existence of an appropriate witness for every failure in H of the translated form, or to give a strict candidate for which that fails.

## From two vertices to arbitrarily deep changes

Start with **ml-boolean-class**. Under strict inclusion Theorem 1 gives a single binary Medvedev theorem testing constancy of any term on a whole class of inputs with identical terminal masks. Its second argument must be kept fresh. The construction uses independently removable markers, with a pair of vertices for each possible source of a marker. Lemma 3 and Proposition 6 check the two distinct roles of the alignment condition. Theorem 10 obtains an independent parameter from two varying kinds of edges. Theorem 16 allows a finite order below a simplex even when its terminal masks differ.

Theorem 13 and Corollary 14 distinguish existence of a unifier from recognition of a particular substitution. One fixed substitution in two letters unifies all binary Medvedev theorems. If H is strictly weaker, one fixed binary theorem also has a sequence of failed substitutions agreeing with that successful substitution on arbitrarily large prescribed finite tests. Composing any two substitutions in the sequence returns the successful one modulo H. It remains unproved that each binary Medvedev theorem is unified in H by some term of this explicit sequence.

## Two sharp thresholds in each arity

Read **ml-sharp-ranks** for the counting consequence. With m inputs and m outputs and m at least three, the rank on a labelled two-vertex simplex can always reach R = 5^m − 3^m + 2^m. Requiring variation on some simplex with identical terminal inputs still allows S = R − 2^m + 3. Under strict inclusion the same theorem makes both bounds exact. For three letters these numbers are 106 and 101 among 125 possible valuations. The argument includes noninjective maps on terminals. Proposition 5 characterizes changes to all pure restrictions within the specified family. The proof uses **ml-boolean-class** and **ml-five-points**.

## Five points for the unrestricted unification test

Start with **ml-five-points**. Theorem 1 reduces equality to attaining one prescribed pair for each binary Medvedev theorem on a five-point order with a twelve-element upset algebra. Theorem 2 strengthens the one-sided reduction below. In the new reduction the mixed value is determined by one pure part and the signs of the edges. The five points are optimal for this kind of test with unrestricted inputs and a finite testing frame validating Medvedev logic. No minimum size of the underlying algebra is asserted.

Theorem 6 gives a precise conditional obstruction. Under strict inclusion one binary theorem would admit exactly 128 of the 144 ordered pairs. The missing 16 are exactly the generating pairs. Theorem 7 classifies all finite testing frames with at most two points in any chain. Corollary 8 formulates the remaining condition using two input assignments and the possible values of one unifier on two overlapping two-vertex simplices.

For the shortest numerical formulation see **Corollary 12** in the same note. Two letters on a labelled two-vertex simplex give 25 valuations. A single substitution always attains 21 valuations and unifies all binary Medvedev theorems in H. For each such theorem individually, a unifier in the same two letters attaining at least 22 would suffice for equality. Under strict inclusion the bound 21 would be optimal for one theorem. Allowing one more input always gives surjectivity, as shown by Corollary 10. The outstanding requirement is that the substituted formula be a theorem of H. The evaluation count by itself cannot establish that.

## A constant pure side and the four conditions

Start with **ml-one-side**. Agreement on all formulas in one dense letter p and one regular parameter C, under the single requirement that C implies p, is equivalent to unrestricted equality. Requiring p also on the other pure side gives unconditional agreement and a four-vertex bound. The translation of Theorem 3 uses exactly four extra vertices relative to a refutation with both original letters false at its root. Lemma 2 keeps a negative witness while the other colour is changed. Proposition 6 separates two outcomes of any hypothetical substitution. One substituted conclusion fails on a two-vertex simplex, while the other holds on every simplex and fails in the candidate logic.

Theorem 7 and **ml-ten-vertices** together classify all 16 subcollections of the four conditions. The full collection gives the sharp finite test below. For each of the 15 proper subcollections agreement on the resulting formula family is equivalent to the full equality problem. This does not establish that any of those families actually separates the two logics.

## A sharp ten-vertex test

Start with **ml-ten-vertices**. Four fixed conditions on the lateral points give agreement for arbitrary additional premises in the two-colour implication family. A list of 90 valued simplices on at most ten vertices suffices. Proposition 6 gives the matching lower bound. Removing just the left condition requiring access to type 5 when type 3 is accessible makes agreement equivalent to full equality. The same holds on the right. The last proposition locates the resulting obstruction, and the corollary gives a necessary property of the terminal matrix of any separating substitution even without imposing the four conditions.

The finite test applies to the guarded family only. The unrestricted problem remains unresolved.

## Simultaneous transfer for the symmetric substitution

Start with **ml-symmetric**. Keep the mixed value of p unchanged. On both pure sides replace it by ρ(p) = ¬¬p ∨ (¬¬p → p). For all implications in the two-colour family, the resulting instance belongs to the candidate logic exactly when it belongs to Medvedev logic. The proof classifies the lateral orders, builds finite representatives for each side and realizes their required failures simultaneously. There are at most 72 profiles per side. The resulting bound of 5,184 concerns a finite list of valued models and does not bound the numbers of vertices.

Changing just the first pure side instead is already equivalent to the full equality problem, as proved in **ml-two-iterations**. The extra negative vertex on each side is essential to the proof of Lemma 2 of **ml-symmetric**. The one-sided case remains unresolved.

## Two iterations with an arbitrary first input

**ml-two-iterations** removes the density restriction on the input of a term in one variable and one fixed regular parameter. If its seven-point evaluation changes the designated value, the second iterate always unifies every Medvedev theorem of the indicated family. A first-iterate failure then requires a pure restriction equivalent to the unary formula ρ. Otherwise, fixing the designated value preserves and reflects theoremhood at every iterate.

The first iterate of one explicit term characterizes the full equality problem. Theorem 4 reduces the remaining first-iterate cases by a finite calculation. Theorem 5 explains an asymmetry. Under strict inclusion the new test of **ml-directed** fails after one pure side is changed by ρ, while changing the other side or both sides makes it a theorem. These results use **ml-four-substitutions** and **ml-directed**. They leave the first-iterate criterion for all Medvedev theorems open.

## Four substitutions and the cost of a witness

**ml-four-substitutions** starts with a factorization in intuitionistic logic. For a dense input and one fixed regular parameter, every density-preserving term other than the identity factors through one of four idempotents. Theorem 2 gives exactly four maximal unifier classes in this restricted order for any missing Medvedev theorem of the indicated form. This is conditional on there being such a theorem. Theorem 3 gives a simultaneous unifier with unrestricted input outside all four classes. Five vertices suffice to show nonfactorization, and six give a sharp validity test for the substituted family.

Theorem 4 treats the different problem of proving the premise while leaving the conclusion unproved. Under strict inclusion the minimum for some separation with one varying input and fixed output parameter is exactly two regular parameters in total. This counts the original fixed parameter. It is achieved even with a dense input. The construction gives an explicit first image in equation (4).

## Which pairs of values can be realized

**ml-directed** computes the possible values of unifiers of a single hypothetical separating theorem on a class of two-terminal orders. Pure successors of a mixed point must be terminal, and each mixed upper cone must be directed within the mixed part. The two pure intervals and the mixed interval in Lemma 2 permit arbitrary finite branching. The theorem includes infinite orders by filtration. The proof uses a new choice of two tests and a way to vary both finite sets in its product without changing the formula.

On the seven-point example, Corollary 5 gives exactly 28 of 29 first values for the separating theorem with a fixed regular second letter, conditional on strict inclusion. The missing value is the intersection of two attained values. It is still unknown in these notes whether structural completeness and disjunction imply closure of these evaluated values under intersections for all Medvedev theorems of the indicated form.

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
