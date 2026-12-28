# Human Guidance and the Development of the Proof

*Jiaxi Feng and Hexuan Zhang*  
*23 November to 28 December 2026*

[Current manuscript](../01_Paper/Medvedev_Uniqueness.pdf) · [Catalogue of the drafts](../02_Review/Catalogue.csv) · [Archive index](../START.html)

This account draws on our research conversations and the surviving drafts. Over these five weeks, we worked with several generations of OpenAI's GPT models. Section numbers refer to the current manuscript, in which Medvedev logic is denoted by $\mathsf{Med}$. We use the notation $\mathsf{ML}$ of the earlier notes. Labels such as N55 refer to the catalogue.

## 1. The initial approach to uniqueness

On 23 November we began working on Friedman's Problem 41. Friedman asked whether four conditions on a set of propositional formulas determine that set uniquely. The condition on implication attracted our attention. It says that $P\to Q$ belongs to the set if and only if every substitution that puts $P$ in the set also puts $Q$ in it.

Drawing on our work in modal logic, we suggested splitting a point of a frame into two distinct, mutually accessible points. In an intuitionistic Kripke model, truth persists as we pass to an accessible point. Applying persistence in both directions shows that the two points agree on every formula. We could therefore gain no new distinction by splitting a point in this way.

We suggested other changes to the frames. We considered adding points to a cone, selecting pairs of points according to the parity of the length of a chain joining them, and counting successors. We also asked the models to look for algebraic and topological formulations of the problem. The [November notes on finite frames](../05_Earlier/pdf/friedman41-bridge.pdf) record one direction of this investigation.

On 12 December, Jiaxi Feng pursued the original question in a separate session with GPT-6.3 Astra. The model found the construction in our [paper on Friedman's original problem](https://arxiv.org/abs/2612.39472). For each nonempty set of propositional letters, the construction gives a solution containing exactly those letters. All these solutions agree on implications.

This left an important question open. An *intermediate logic* contains intuitionistic propositional logic, is contained in classical propositional logic, and is closed under modus ponens and uniform substitution. If it contained a letter $p$, substituting $\bot$ for $p$ would put $\bot$ in the logic. Thus none of the solutions just described could settle uniqueness among intermediate logics. On 13 December we returned to that question.

## 2. Attempts to establish uniqueness

For intermediate logics, Friedman's conditions amount to two familiar properties. A logic $H$ has the *disjunction property* if $P\vee Q\in H$ implies $P\in H$ or $Q\in H$. It is *structurally complete* if it contains $P\to Q$ whenever every substitution sending $P$ into $H$ also sends $Q$ into $H$.

Suppose $H$ has both properties. Prucnal proved that $H\subseteq\mathsf{ML}$. To prove uniqueness it therefore remained to establish

$$
\mathsf{ML}\subseteq H.
$$

A *finite simplex* consists of the nonempty subsets of a finite nonempty set, ordered by reverse inclusion. Medvedev logic consists of the formulas valid on every finite simplex. One natural approach was therefore to take a formula outside $H$ and construct a countermodel to it on a finite simplex.

At our suggestion, the models investigated this approach through finitely generated Heyting algebras, Esakia spaces, finite Kripke frames and their products. We wanted the argument to work even if $H$ lacked the finite model property or Kripke completeness.

The [work on finite frames and free algebras](../05_Earlier/pdf/friedman41-followup-review.pdf) reduced the question to a fragment with two letters. The [later notes on witnesses](../05_Earlier/ml-two-cover-transfer.md) describe cases in which several requirements can be realized on one simplex.

The difficulty was already apparent in a simple situation. Suppose that several implications fail at a point. For each implication, we may be able to construct a suitable witness to its failure on a finite simplex. Can all these witnesses be realized on the same simplex while preserving the requirements at the newly introduced points?

## 3. The failure of local constructions

As the investigation continued, we became increasingly concerned that the successive reductions were leaving the principal difficulty untouched. We asked the models to reassess the work from the perspective of an independent referee and to identify the assumptions common to the unsuccessful approaches.

In particular, we asked for examples that would test the passage from separate witnesses to a simultaneous choice.

[Note N46](../03_Notes/05_Rounds/five-point-test.pdf) gives a particularly instructive example. A substitution assigns formulas to two letters. Given prescribed truth values for the two resulting formulas, a *lift* is a valuation of the input letters that realizes those values. In the example, a lift exists on every proper upward closed subset of a five-point order. No lift exists on the whole order.

The order consists of two forks with the same two endpoints and one extra point below just one endpoint. To realize both forks, we must choose particular input values at the shared endpoints. The extra point requires a different choice at one of them. Deleting any one of the three lower points removes the conflict. The example tells us exactly which inference fails when we try to combine the local valuations.

We also investigated possible counterexamples to uniqueness. Certain [products of finite frames](../05_Earlier/pdf/ml-product-candidates.pdf) provided natural candidates with the disjunction property. Establishing structural completeness for these candidates again required compatible choices of substitutions under arbitrary valuations.

The same difficulty had thus arisen in our attempts to establish either answer to the problem.

## 4. Computability and the space of intermediate logics

We subsequently encouraged the models to reconsider the problem from the standpoint of computability and topology. This direction was motivated in part by [Almeida and Knudstorp's proof of the undecidability of Medvedev logic](https://arxiv.org/abs/2609.13359).

One of [our suggestions](../05_Earlier/research-proposal.md) was to investigate the following condition. Given $A$ and $B$, suppose we could effectively produce a finite list of substitutions. Whenever $A\to B\notin\mathsf{ML}$, the list would have to contain a witness, that is, a substitution $\sigma$ such that $\sigma A\in\mathsf{ML}$ and $\sigma B\notin\mathsf{ML}$.

The algorithm need never identify a successful entry. For each pair, a candidate intermediate logic with the disjunction property would have to contain $A\to B$ or admit a witness from the list. A failure of this test can be recognized from finitely many membership decisions. Under our assumption, these tests would define an effectively closed class of intermediate logics with the disjunction property. Each member would be structurally complete, and $\mathsf{ML}$ would belong to the class. Uniqueness would then make $\mathsf{ML}$ an effectively closed singleton and hence decidable.

[Note N38](../03_Notes/04_Unification/binary-witnesses.pdf) gives a computational obstruction. Even for one fixed premise in two letters and conclusions in the same letters, a procedure supplying such lists would compute the halting problem.

We also considered a [sequence of approximations](../03_Notes/05_Rounds/first-rounds.pdf) to the class of structurally complete logics. We began with all intermediate logics contained in $\mathsf{ML}$ and having the disjunction property. For each rule and each finite list of formulas, a candidate had to agree on that list with some logic from the previous round satisfying the requirement for that rule. The choice of logic could depend on the rule and the list. The class $\mathcal K_\omega$ in Section 11 consists of the candidates that survive every finite round.

Our conjecture at the time was that

$$
\mathcal K_\omega=\{\mathsf{ML}\}.
$$

[Corollary 11.4](../01_Paper/Medvedev_Uniqueness.pdf#page=35) refutes the conjecture. Both $\mathsf{ML}$ and the logic constructed in the paper survive, since each can serve as its own witness at every round.

## 5. From testing structural completeness to constructing it

The decisive change came when we turned to the construction of a structurally complete logic by successive extensions.

Suppose that $K$ is an intermediate logic. A rule from $P$ to $Q$ is *admissible* in $K$ if every substitution sending $P$ into $K$ also sends $Q$ into $K$. For each such rule, we adjoin $P\to Q$ as an axiom. Write $K^+$ for the least intermediate logic containing all these implications.

Structural completeness now takes a particularly simple form.

$$
K\text{ is structurally complete}\quad\Longleftrightarrow\quad K^+=K.
$$

Let $\mathcal D$ consist of the intermediate logics with the disjunction property that contain Chen's strong union axiom. The new axioms could in principle make a disjunction provable without making either disjunct provable. [Lemma 6.2](../01_Paper/Medvedev_Uniqueness.pdf#page=15) rules this out for $K\in\mathcal D$. Thus $K^+\in\mathcal D$ as well. A key step in the proof was the [product lemma](../01_Paper/Medvedev_Uniqueness.pdf#page=13). It allows us to combine two refutations while preserving the property that one substitution matches all the truth values on a given finite list of formulas. Different lists may use different substitutions.

Two earlier constructions came into play. The nine-point obstruction in the [notes on free algebras](../05_Earlier/pdf/friedman41-followup-review.pdf) led to the seven-point frame in Section 4. This frame separates the starting logic $K_0\in\mathcal D$ from $\mathsf{ML}$ by a formula $B_*\in\mathsf{ML}\setminus K_0$.

The [two-point extension of 21 December](../05_Earlier/pdf/ml-two-point.pdf) supplied the idea for the translation $\mathsf T$ of Section 7. We needed a version that worked before structural completeness had been reached. [Proposition 7.8](../01_Paper/Medvedev_Uniqueness.pdf#page=21) gives precisely this implication for $K\in\mathcal D$.

$$
\mathsf T(A)\in K^+\quad\Longrightarrow\quad A\in K.
$$

This result brought us close to a construction of a second logic. One difficulty remained.

## 6. The last obstruction

Put $L_0=K_0$ and $L_{n+1}=L_n^+$. Since $B_*\notin L_0$, the implication just proved gives $\mathsf T(B_*)\notin L_1$, then $\mathsf T(\mathsf T(B_*))\notin L_2$, and so on. By [Lemma 7.2](../01_Paper/Medvedev_Uniqueness.pdf#page=17), each translate still belongs to Medvedev logic. The formula witnessing the omission may change at every step.

In one early iteration the $n$th translate of a chosen formula first appeared at stage $n+1$. All these formulas belonged to the union of the finite stages.

The distinction between the following two assertions became crucial.

$$
\forall n<\omega\;\exists F\in\mathsf{ML}\;(F\notin L_n),
$$

$$
\exists F\in\mathsf{ML}\;\forall n<\omega\;(F\notin L_n).
$$

The first assertion leaves open the possibility that the union is Medvedev logic itself. For the transfinite construction, we needed a single formula that would remain absent until the construction reached a stationary stage.

This was the outstanding problem recorded on [the last page of N55](../03_Notes/07_Diagonal/admissible-implications.pdf#page=9).

## 7. The diagonal construction

The first proof in the archive, [N56](../03_Notes/07_Diagonal/second-logic.pdf), used a program. From its code $e$ one can write down a formula $J_e$ describing a computation and its output. The program was chosen to print a description of $\mathsf T(F)$, where $F=B_*\wedge J_e$. In this way the printed formula depends on the code of the program that prints it.

[Note N57](../03_Notes/07_Diagonal/finite-diagonal.pdf) replaced the program by a finite construction on formula trees. Both drafts are dated 27 December. The [integrated draft N58](../01_Paper/nonuniqueness.pdf) of 28 December gives the general form of the argument.

We first write down an expression containing a blank. We then describe the syntax of this expression, treating the blank as a single symbol. Finally, we fill the blank with the description just obtained. The description is complete before we insert it.

For the starting formula $B_*$, this construction gives a formula $F$ with $B_*$ as a conjunct and two further properties.

1. A simplex refuting $F$ yields a simplex with fewer vertices refuting $\mathsf T(F)$, and hence a still smaller one refuting $F$.
2. For every logic $K$ in $\mathcal D$, if $F$ belongs to $K$, then so does $\mathsf T(F)$.

The first property establishes $F\in\mathsf{ML}$ by descent. Applying the second property to $K^+$ and using the translation obtained earlier gives

$$
F\in K^+\quad\Longrightarrow\quad\mathsf T(F)\in K^+\quad\Longrightarrow\quad F\in K.
$$

The formula on the left is exactly the formula on the right. This is [Proposition 10.5](../01_Paper/Medvedev_Uniqueness.pdf#page=32) in the current manuscript and [Proposition 10.4](../01_Paper/nonuniqueness.pdf#page=21) in N58.

Since $B_*$ is a conjunct of $F$, the initial logic omits $F$. The displayed implication ensures that it remains absent at every successor stage. At a limit stage we take the union. Every formula in the union has appeared at an earlier stage. The same observation shows that the disjunction property passes to the union.

The language is countable. If the logic grew strictly at every countable ordinal, we could choose a distinct new formula at each of uncountably many stages. Thus the construction reaches a stage at which it adds nothing. The resulting logic $H_*$ is structurally complete, has the disjunction property and omits a theorem of Medvedev logic.

## 8. The role of human guidance

We proposed constructions, supplied research notes and asked the models to identify the extra assumptions in their arguments. When a proposed proof combined several local choices, we asked what ensured that they agreed. We asked for a fresh assessment of the attempts to prove uniqueness. We then pursued nonuniqueness and brought proposals on computability and topology from separate investigations into the discussion.

The models developed detailed arguments and counterexamples in response. In the later work with GPT-6.3 Astra, the program construction and its replacement by a finite description supplied the missing step. We also used the model to draft and revise the paper.

Several ingredients of the final proof had originally been developed in the course of attempts to establish uniqueness. Their eventual use in a proof of nonuniqueness was one of the more unexpected features of the investigation.

In trying to prove uniqueness, we had hoped to turn arbitrary countermodels into finite simplices. In the eventual proof, the descent argument starts with a simplex and produces a smaller one. The argument for arbitrary logics has a different task. It carries the same formula back by one stage. Separating these two tasks allowed us to use the earlier work on frames and substitutions without assuming that an arbitrary candidate logic has the finite model property.
