# Separating terminal colours at two covers

Research note, 26 December 2026 · Working proof · Medvedev uniqueness

## 1. Statement and scope

Let $H$ be a substitution-closed intermediate logic with the disjunction property, structurally complete for finitary single-conclusion rules. A simplex is $M_V=(\mathcal P(V)\setminus\{\varnothing\},\supseteq)$ for a nonempty finite set $V$. Its points are called teams. Write $\mathrm{ML}$ for validity on these simplices.

Let $P$ be a finite poset with least element $r$ and exactly two covers $a,b$ of $r$. At each of $r,a,b$ allow any finite list of downsets of $P$ containing the specified label. There are no requests at other labels. A realization is an increasing labelling $g$ taking the least point to $r$ such that every occurrence of a label $c$ and every downset $K$ on its list satisfy

$$
g(w)=c \quad\Longrightarrow\quad
\exists w'\ge w\quad c<g(w')\in K. \tag{1}
$$

We start with a realization with clopen fibres on a principal cone of the prime-filter space of a free $H$-algebra on a finite alphabet. A **solution** is a realization on a finite simplex. Finding a solution only requires (1) and the root label. The intermediate constructions may preserve more data.

Colour the terminals of the starting cone with a finite palette $D$. Write $S(w)$ for the set of colours of terminals above $w$. Say that a request $K$ at $c$ **excludes** $i$ if

$$
c<g(v)\in K \quad\Longrightarrow\quad i\notin S(v)
$$

throughout the cone under consideration. A colour is **required** at $c$ if every occurrence of $c$ sees that colour. These two conditions concern different points. One refers to answers and the other to sources.

**Theorem 1.** Suppose every occurrence of $r$ sees both covers and has support $D$. Suppose each colour can be assigned to a cover at which it is required and at which some request excludes it. Then there is a solution. The assigning cover and the request may depend on the colour.

**Corollary 2.** Let $x$ be a maximal occurrence of $r$ in an ordinary realization. If every occurrence of either cover above $x$ retains all the individual terminals of $x$, the system has a solution. No decomposition of $x$ into a product is assumed.

Theorem 14 in [OW] assumed full support at both covers and a product of points on complementary palettes having label $r$. Sections 3–5 below explain how to obtain the product when needed. Theorem 1 also permits a point at one cover to lose colours assigned to the other. The number of passive labels, the height above the covers and the lengths of the three lists are unrestricted. Proposition 6 weakens the exclusion test. Corollary 7 applies even if terminals are grouped by a common upper bound on their labels. This does not give the transfer for arbitrary systems of requests.

## 2. Inputs and a persistence observation

We use the following results of the accompanying notes. All references are to the copies in the research archive.

* [ER] *Preserving restrictions to terminal colours*, Sections 2–5, Theorems 2 and 4. A restriction $w|L$ is the least extension seeing just colours in $L$. Its support is $S(w)\cap L$. The empty restriction is a formal top $1$, which never counts as an answer. Restrictions commute by intersecting their indices. One can keep the support and the values of a finite record at every restriction, in pointwise order with supports ordered by reverse inclusion. These are its **profiles**. For requests only at the least record, an exact simplex solution exists with all profile identities preserved. For $w\le w'$ there is an increasing cube from $w$ to $w'$ with one coordinate per colour of $S(w)$. Along a change of coordinate $i$, the restriction away from $i$ stays fixed.
* [OW] *Common terminals and simultaneous extensions*, Sections 2 and 7, in particular Lemma 11. We use the product $*$ in a whole free space. It is increasing, associative and commutative, with a formal identity $1$ above the space. It satisfies $u*v\le u,v$, supports combine by union, and restriction distributes over the product. Every advance of a product is the product of advances, with either factor also allowed to disappear. On a finite alphabet the product is continuous. We also use the exact transfer of Lemma 11 for projected requests, as specified below.

In a **projected** system $f$ gives the finite record, $g=\pi f$ its increasing projection and $r$ has only one record over it. A request at a record specifies a downset of records. An answer must belong to this downset and **strictly increase the projection**. An exact solution preserves the indicated supports, the restriction equations and the permitted terminal profiles. Lemma 11 of [OW] gives an exact solution if every full record of projection $d>r$ has no requesting record projecting to a value at or above $d$. Here full means seeing the whole palette of the current factor.

The finite diagram of [ER, Section 2] permits passage from a cone to a whole free space, retaining profiles and any finite requirements to see sets of records. To recall the reason, name the principal upsets of the record order by letters $p_q$, put $e_q=\bigvee_{q'>q}p_{q'}$, and forbid truth patterns other than principal downsets. Visibility of a member of $B$ at $q$ is expressed by

$$
\left(p_q\land\bigwedge_{v\in B}(p_v\to e_v)\right)\to e_q .
$$

The implication from the diagram to $e_{\min}$ fails on the original cone. Structural completeness provides a substitution proving the diagram and omitting $e_{\min}$ at the new least point. Visibility of restrictions and terminal records gives the exact profile identities by leastness. A prohibition on a pair of comparable profiles is retained by also recording the complement of the downward closure of the forbidden upper fibre. In particular one can retain persistence conditions on full points. Because all new profiles come from the old space, a required or excluded colour stays required or excluded, respectively.

Write $D=I\sqcup J$ for the colours assigned to $a,b$, respectively. For $c=a$ put $E=I$, and for $c=b$ put $E=J$. If $g(w)=c$, $w'\ge w$, $i\in E$, and

$$
i\in S(w'),\qquad w'|(D\setminus\{i\})=w|(D\setminus\{i\}),
$$

then $g(w')=c$. Indeed, an answer excluding $i$ lies above the common restriction. A strict increase at $w'$ would itself be an answer by downward closure, although it sees $i$. We will also use this observation along a chain of the interpolation cube. In particular a change in a factor whose colours lie in $E$ preserves $c$ if the resulting product still sees all of $E$. For simplex factors one can simply delete vertices one at a time.

## 3. One cover with a persistence condition

**Lemma 3.** In an exact projected system suppose the root must see two distinct covers $d,c$. Only the root and records projecting to $c$ have requests. The root and all records projecting to $d$ are full. Every full extension of a point projecting to $d$ still projects to $d$. Then there is an exact solution preserving visibility of both covers. Records projecting to $c$ may have smaller supports.

This is the version of [OW, Lemma 13] needed here. We give the proof because allowing smaller supports at $c$ changes the induction.

**Proof.** Induct on the size of the nonempty palette $D$. Pass to a whole free space, imposing the two root visibility conditions by principal downsets. Choose $y$ projecting to $d$ and $z$ projecting to $c$. Their product projects to $r$. Choose $w\ge z$ maximal with $g(y*w)=r$ and then $x\ge y$ maximal with $g(x*w)=r$. These choices exist by compactness and closedness of the order. Write

$$
F(u,v)=f(u*v),\qquad h(u,v)=g(u*v),\qquad u\ge x,\ v\ge w.
$$

Allow either coordinate to be $1$, excluding $(1,1)$. A strict column $v>w$ has all entries projecting at or above $d$, since $g(y*v)=d$ by maximality of $w$ and $y*v\le y$. This includes deletion of the column. For actual strict columns the pure second entry also dominates $c$. The root projection occurs only at $(x,w)$.

Put $W=S(w)$ and $C=D\setminus W$. Consider an actual row $u$ with $h(u,w)=c$ and $S(u)=S(x)$. Its product with $w$ is full. For $i\in W$, if $u$ also sees $i$, then $u*(w|(D\setminus\{i\}))$ is full. It extends a point of projection $d$ in a strict column and extends $u*w$ of projection $c$. Persistence at $d$ rules this out. Thus

$$
S(u)=S(x)=C\ne\varnothing. \tag{2}
$$

The same argument shows that every strict column loses some colour of $W$ whenever such a row exists. No assertion like (2) is needed for a row of smaller support.

First select a simplex of columns. Use the pure second entry and all mixed entries as a vector, with profiles relative to $W$. There are finitely many vectors and their fibres are clopen, since a clopen subset of a compact product of these spaces is a finite union of clopen rectangles. Distinguish $w$ by its root test against $y$. At the least column impose the following downset tests.

1. If $g(w)=c$, retain its requests on the pure second entry.
2. At each $(u,w)$ of projection $r$ or $c$, whenever an actual strict column at that row answers a request, require a strict column within the corresponding downset at that row.

The tests in item 2 are strict in the required entry since every strict column dominates $d$. The pure tests are strict for the same reason. Apply [ER, Theorem 2] and pass to a minimal team of least column. Each proper nonempty team has a strict column. Keep representatives $v_T$ for the selected columns, with $w$ at the full team.

Next use the pure first entry and all selected column entries as row vectors, with profiles relative to $S(x)$ and projection $h(u,w)$. At $(u,w)$ of projection $r$ or $c$, discard requests already supplied by a pure entry at the current coordinates or a selected strict column. Every remaining request has a witness by advancing the row alone at $w$. Indeed an answer using a strict actual column lowers to that column at the current row, still strictly above the source in projection. A pure first answer lowers to the current pure first entry since it dominates $d$. A pure second answer at a strict column likewise lowers to the mixed entry in that column. The current pure second entry was checked separately. These arguments use only downward closure. Retain the remaining tests on the entry at $w$.

If no full row projects to $c$, apply [OW, Lemma 11]. Otherwise (2) gives a nonempty smaller palette $C$, since $W$ is nonempty. We have a row projecting to $c$ on the column at $w$. A point of projection $d$ must also occur on that column. It is full, so neither pure side nor any strict column can supply it. Require both projections at the least row. Projection $d$ requires all of $C$ there and persists on full row advances. Induction gives the row solution. For a one-colour palette the smaller nonempty case cannot occur.

Evaluate the selected vectors on the disjoint union of the two simplices, using the pure entries when one part is empty. Order follows separately in each coordinate. To restrict a mixed entry, first restrict the row in its selected column, then restrict the column at the restricted row representative. This works because the column vectors recorded every original row. Thus restriction equations and terminal data are retained. Only the initial column and its pure second entry can have outstanding requests. They were handled in the two selections. This proves the lemma. $\square$

## 4. Products on complementary palettes

For rooted factors $U,V$ write $U\odot V$ for the coordinate order on $(U\cup\{1\})\times(V\cup\{1\})$ with $(1,1)$ removed. Supports combine by union. A factor can advance or disappear. Restrictions act separately.

**Lemma 4.** Suppose $I,J$ are nonempty. Let $U,V$ be free cones or finite simplices with palettes $I,J$, respectively. If $U\odot V$ has a realization as in Theorem 1, it has a simplex solution.

**Proof.** Restrict to the cone of a maximal occurrence $(x,y)$ of $r$. Both coordinates are present and full in their respective palettes. Continue to write $U,V$ for the restricted factors and $h(u,v)$ for the labelling. Include deletion when referring to positions in a vector. The sole root occurrence is $(x,y)$.

We first select columns, independently of the later selection of rows. Record at each actual $v$ the entire column $(h(u,v))_u$, including its pure entry, and take profiles on $J$. Project by

$$
\lambda(v)=h(x,v).
$$

The least projection occurs only at $y$. For an actual $v>y$ we have

$$
h(u,v)=a
\quad\Longleftrightarrow\quad
\lambda(v)=a\ \text{ and }\ S(u)=I. \tag{3}
$$

Indeed the forward implication uses $r<\lambda(v)\le a$ and required colours. The converse follows by moving the first coordinate alone and applying Section 2. Also, $\lambda(v)=b$ requires all of $J$ and persists at every full extension of $v$.

Impose the following tests on columns.

1. At $y$, require each of $a,b$ occurring as $\lambda(v)$ at an actual $v>y$, by the principal downset of that projection.
2. Whenever $h(u,v)=a$ and a request $K$ at $a$ can be answered by advancing this column alone to an actual $v'>v$, impose the downset test
   $$
   h(u,\widetilde v)\in K,\qquad \lambda(\widetilde v)>\lambda(v).
   $$
   This applies both at $y$ and at proper columns. At $y$ the increase follows from uniqueness of the root. At a proper column it follows from (3), since $u$ retains $I$ and the entry at $v'$ strictly exceeds $a$.

There are finitely many different tests. To determine on the record whether to impose item 2, add the bit for the complement of the downward closure of

$$
\{v'\in V:a<h(u,v')\in K\}.
$$

The bit is increasing and clopen. At a tested entry of value $a$ an answer in this set is automatically strict. Only finitely many such bits are needed, since equal rows give identical tests. Take profiles after this refinement.

If no full proper column projects to $a$, [OW, Lemma 11] applies. The only possible requesting proper projection is $a$, which covers $r$. If some full proper column $v_a$ projects to $a$, there must be a proper column projecting to $b$. Indeed $h(u,y)=b$ would persist to $h(u,v_a)=b$, contradicting $h(u,v_a)\ge a$. Hence an occurrence of $b$ visible from the root uses a proper column, and that column is actual since $b$ requires $J$. Its projection is $b$. Apply Lemma 3 with $d=b$ and $c=a$. If the factor was already a simplex, it can be kept as it is. In every case pass to a minimal team of least column, so proper teams represent proper columns.

Select rows by exactly the same construction with $I,J$ and $a,b$ exchanged, projecting by $h(u,y)$. This selection refers to **all original columns**. Neither construction restricts the index set of the other. Use their disjoint union and evaluate entries on representatives, with deletion for a missing part. The row and column vectors make this well defined and increasing. As in Lemma 3, restriction of the two coordinates successively proves the restriction identities. The full team has label $r$ and no proper team has that label.

Both covers are still visible. An original occurrence of a cover on a mixed point yields that same cover at a boundary by lowering one coordinate to the initial one while the other is strict. Such a boundary value was selected by item 1 or its row counterpart. If the occurrence was pure, either its pure initial value already gives the cover, or the same argument gives a strict boundary value. In fact the initial pure point is proper, so its projection cannot be $r$. Visibility of both covers suffices for all root requests since every strict answer lies above a cover.

It remains to check every occurrence of $a$. Work first on the original pair $(u,v)$ representing the selected teams. It has $S(u)=I$. Take an answer $(u',v')$ to $K$.

* If the answer loses an $I$-colour, restrict the current row to $S(u')$, keeping the column fixed. This stays below the answer and strictly increases the label because $a$ requires all of $I$. Exact restrictions give this answer on the selected simplex, including the case of an empty row.
* Otherwise $h(u,v')>a$. Equality would persist along the full row advance to $u'$. Downward closure gives $h(u,v')\in K$. Deletion of the column is directly available. For a proper actual source column, item 2 gives a strict answer by (3). At the initial column item 2 may give a proper column still carrying $a$ at this row. In that case the proper-column argument just proved supplies the answer there, which also serves at the original position.

If the source column is absent, only the first alternative is possible. Interchanging the factors and covers checks every occurrence of $b$. This proves Lemma 4. $\square$

## 5. Obtaining the separated product

Suppose that the system in Theorem 1 has no solution and that $I,J$ are nonempty. Use the diagram of Section 2 to work on a whole free space $X$ with least point $o$. Keep the exact supports and restrictions, the requests and the visibility of both covers at every $r$. The conditions on colours still hold.

**Lemma 5.** For every occurrence $w$ of $b$, every $j\in J$ and every terminal $t$ of $X$ of colour $j$, there is a $u\ge w$, allowing deletion, such that

$$
g(u*t)=b. \tag{4}
$$

The symmetric assertion holds at $a$ for colours in $I$.

**Proof.** Suppose (4) fails. On $\uparrow w$ record the two entries

$$
A(u)=g(u),\qquad B(u)=g(u*t).
$$

Keep $B(1)=g(t)$ separately. We have $B(u)\le A(u),g(t)$, and whenever $A(u)=b$, necessarily $B(u)=r$. In particular $B(w)=r$. Since $w$ sees $j$, $S(w)=S(w*t)=D$.

On $(\uparrow w)\odot\{t\}$ the two entries, with the extra singleton of value $g(t)$, form a realization by the product lifting law. Pass the **pair of entries on the first factor** to a new whole free space $X'$ with root $o'$. Here are details of what the diagram retains.

* Take the support of the first factor and all restrictions of the pair. The support of the mixed position is the first support together with $j$. The pure extra singleton has its old colour and label.
* At a pure first position impose its requests and any required cover visibility on first entries. At a mixed position any required set of successor labels can be tested by asking to see a record with either entry in that set, unless the extra singleton already supplies a label in it. This describes all successors, including deletion of either factor.
* The inequalities, the implication $A=b\Rightarrow B=r$ and the support conditions are properties of the allowed records. Thus they remain true. The singleton alone has no outstanding requests, since it was already a terminal.

We obtain a realization on $X'\odot\{t\}$ with $A(o')=b$, using the same notation for the new entries. In this product $t$ denotes a separate vertex. No map identifying points of the two free spaces is needed.

For each $k\in J$ choose one terminal $s_k$ of $X'$ of that colour. Starting at $o'$, successively make the replacements

$$
z\ \longmapsto\ (z|(D\setminus\{k\}))*s_k,\qquad k\in J. \tag{5}
$$

One must justify this step without assuming that the displayed product is an extension of $z$. After the first few replacements let $L$ be the set of colours already treated. Then

$$
z=(o'|(D\setminus L))*\prod_{\ell\in L}s_\ell .
$$

For $k\notin L$, both $o'|(D\setminus(L\cup\{k\}))$ and $s_k$ lie above the idempotent $o'|(D\setminus L)$. Their product lies above it too. Thus in this particular sequence each replacement is an advance. All colours remain and the restriction away from $k$ is unchanged. Section 2 therefore keeps $A=b$ at every step. At

$$
z_*=(o'|I)*\prod_{k\in J}s_k
$$

we still have $A(z_*)=b$, hence $B(z_*)=r$.

The product of $\uparrow(o'|I)$ with the simplex on the vertices $s_k$ and the separate vertex $t$ now carries a realization with root label $r$. To see this, multiply the retained first coordinate and the retained $s_k$ in $X'$, and record the presence of $t$ separately. This is a bounded map onto the cone of $(z_*,t)$ by repeated product lifting. The supports combine by union. The two factors have disjoint palettes $I,J$, even though the second factor has two vertices of colour $j$. Lemma 4 gives a solution, a contradiction. This proves (4). $\square$

**Proof of Theorem 1 for nonempty $I,J$.** Start with any point labelled $b$. We show inductively that for every $L\subseteq J$ there is a point labelled $b$ of the form

$$
v*\prod_{k\in L}t_k,\qquad S(v)\cap L=\varnothing, \tag{6}
$$

where $t_k$ is a single terminal of colour $k$ and $v$ may be absent. For $j\in J\setminus L$ apply Lemma 5 to the point (6), with a terminal $t_j$ of colour $j$. Lift the resulting $u$ through (6). It must retain every $t_k$ already chosen, since $u*t_j$ has label $b$, hence sees all of $J$, and no other factor supplies $k$. Now remove colour $j$ from the residual factor alone. The factor $t_j$ retains $j$, and the restriction of the product away from $j$ does not change. Section 2 keeps the label $b$. This proves (6) for $L\cup\{j\}$.

At $L=J$, the residual factor has support in $I$. The point

$$
p=(o|I)*(o|J)
$$

lies below (6) by leastness of restrictions and idempotence of $o|J$. The same conclusion holds if the residual factor is absent. Hence $g(p)\le b$. The symmetric construction gives $g(p)\le a$ for the **same** $p$. Since $a,b$ are distinct covers, $g(p)=r$. Pulling back along multiplication on $\uparrow(o|I)\odot\uparrow(o|J)$ gives a realization to which Lemma 4 applies, contradicting the assumed absence of a solution. $\square$

**Proof for an empty part.** First restrict to a maximal occurrence of $r$ so there is only one profile over the root. Its support is still $D$ and both covers are visible. If all colours are assigned to $a$, this cover requires full support and persists along every full advance by the cube argument. Every strict answer at $a$ must therefore lose a colour. The restriction to its remaining colours is already a strict answer by downward closure and full support at $a$. Keep profiles and omit these requests temporarily. Lemma 3 applies with $d=a$ and $c=b$. Its exact solution restores every omitted request by taking the indicated subteam. If all colours are assigned to $b$, interchange the covers. This completes Theorem 1. $\square$

## 6. Consequences and limits

**Proof of Corollary 2.** Work above $x$ and distinguish its terminals individually. The only occurrence of $r$ is $x$. If a cover is missing, restriction to the image leaves requests at the root and at most one other label. The one-cover theorem [CT, Corollary 17] gives a solution.

For each terminal $i$, consider the label $m=g(i)$. In the full-support situation $m$ dominates both covers. If every request at both covers has a strict answer in $P$ at or below $m$, choose one such answer for each. Together with $r,a,b,m$ the chosen labels form a finite order with a bottom and a top meeting every list. All strict answers above a cover are passive. Such an order is a bounded image of a simplex. For example use one vertex per interior point and two extra vertices. Map the full team to the bottom, a team omitting only a nonempty chain of interior vertices to the greatest omitted one, and all other proper teams to the top. Further deletion lifts every advance.

Thus, in the absence of a solution, some request at one of the covers has no strict answer below or equal to $g(i)$. This request excludes $i$. Assign $i$ to that cover, which requires $i$ by hypothesis. Theorem 1 gives the contradiction. $\square$

**Proposition 6 (a weaker hypothesis).** For each cover $c$ form the set

$$
E_c=\{i:\ \text{every occurrence of }c\text{ sees }i
\text{ and some request at }c\text{ excludes }i\}.
$$

Put $\bar i=D\setminus\{i\}$. Let $F_c$ consist of the colours required at $c$ for which the following holds throughout the cone.

$$
g(y)=c,\quad y\le z,\quad i\in S(z),\quad
y|\bar i=z|\bar i\quad\Longrightarrow\quad g(z)=c. \tag{7}
$$

Then $E_c\subseteq F_c$. Theorem 1 continues to hold with $D=F_a\cup F_b$ in place of $D=E_a\cup E_b$.

**Proof.** The inclusion is the observation of Section 2. After assigning each colour to a cover witnessing membership in $F_c$, the proofs of Lemma 4, the replacements (5) and (6), and the empty-part argument use only required colours and (7). We explain why (7) can be retained in the two passages to whole free spaces. Equality of two restrictions cannot simply be read off from equality of their labels.

Fix an assigned pair $c,i$. The set of pairs $(y,z)$ with $y\le z$, $g(y)=c<g(z)$ and $i\in S(z)$ is compact. For every such pair the restrictions satisfy $y|\bar i<z|\bar i$, by (7) and monotonicity. A clopen upset separates these restrictions, containing the second and omitting the first. This includes the case of the isolated formal top. By continuity of restriction and compactness finitely many such upsets suffice for all the pairs. Include their truth values in the record and take profiles. Forbid comparable profiles with the indicated label increase and retained colour but equal test values at the two restrictions. The original cone satisfies all these prohibitions, so the diagram of Section 2 preserves them. In a new realization, actual equality of restrictions implies equality of the recorded test values by the profile identities. This proves (7) there.

For the second passage in Lemma 5 start with $(\uparrow w)\odot\{t\}$. The map given by multiplication, with pure points mapped to themselves, preserves supports and commutes with restrictions. Thus (7) holds on this product. It is the union of two clopen copies of $\uparrow w$ and one isolated singleton. The coordinate order is closed, clopen upsets separate ordered pairs of distinct points, and restrictions are continuous. The same finite separation argument applies. For clarity, each row records the tests at its pure and mixed positions. Restriction of either position restricts the row and keeps the additional vertex exactly when present and allowed. If the row disappears, the result is the fixed singleton or the formal top. Hence the test values at every restricted position are determined by the row profile and these two constants. A comparison with two actual rows is a comparison of the rows with the additional vertex either retained, absent throughout or deleted. Impose the finite pair prohibitions for each of these three cases, including equality of the rows. A comparison ending at the extra singleton is checked on the individual mixed record. No strict comparison starts at that singleton. This preserves (7) on the new product. It also passes to the final products used in Lemmas 4 and 5 by the same commutation with restrictions. The proofs now apply unchanged. $\square$

**Corollary 7 (one-sided loss).** Suppose an ordinary two-cover realization as in Section 1 has no solution. Take any maximal occurrence $x$ of $r$. Partition the terminals above $x$ into any nonempty colour classes such that for each class $i$ there is a label $m_i\in P$ above or equal to every terminal label in that class. For some colour $i$ and after possibly exchanging $a$ and $b$, all of the following hold.

1. The point $x|\bar i$ is actual and has label $a$. Some request at $a$ has no strict answer in $P$ at or below $m_i$ and hence excludes $i$.
2. Every occurrence of $b$ above $x$ sees $i$. There are $x<y<z$ with
   $$
   g(y)=b<g(z),\qquad i\in S(z),\qquad y|\bar i=z|\bar i .
   $$
   In particular $S(y)=S(z)$ as sets of colours.
3. At this same $y$, each request at $b$ has a strict answer that sees $i$. The answers may differ.

**Proof.** Both covers occur and both lists are nonempty, since otherwise [CT, Corollary 17] suffices. For each $i$, some request at one of the covers has no strict answer in $P$ at or below $m_i$. Otherwise the construction in the proof of Corollary 2, using $m_i$ as top, would give a solution. The request excludes $i$ since any point seeing a terminal of that colour has label at most $m_i$.

For a cover $c$ let $L_c$ be the set of colours missed by at least one occurrence of $c$ above $x$. We have

$$
i\in L_c\quad\Longleftrightarrow\quad
x|\bar i\ne 1\ \text{ and }\ g(x|\bar i)=c. \tag{8}
$$

Indeed if $g(v)=c$ misses $i$, then $x<x|\bar i\le v$. Maximality of the root occurrence gives $r<g(x|\bar i)\le c$, which forces equality with $c$ since $c$ covers $r$. Conversely the restriction itself misses $i$. In particular $L_a\cap L_b=\varnothing$.

By Proposition 6 choose $i\notin F_a\cup F_b$. Name the cover with the request just found $a$. Then $i\notin E_a$, so $i\in L_a$. Equation (8) gives item 1 and shows that $i\notin L_b$. Hence $b$ requires $i$. Since $i\notin F_b$, (7) must fail at $b$, proving item 2. For item 3 take any answer $v$ at $y$ to a request $K$ at $b$. If it misses $i$, then $z\le z|\bar i=y|\bar i\le v$. Thus $b<g(z)\le g(v)\in K$ and $z$ is itself an answer seeing $i$. $\square$

In particular one can use singleton classes, or one class per terminal label. In the latter case some occurrence must lose **all** representatives of one terminal label. Thus it suffices for a solution that both covers always see every terminal label, even if they lose individual terminals. More generally one can choose a maximal label above each terminal label and group by the chosen upper bound.

For comparison, [OW, Corollary 17] obtains one distinguished terminal for which the conclusion about answers holds at **every** occurrence of the other cover. It does not assert loss at the exceptional cover. Here the loss and the strict change with fixed restriction concern the **same** colour, for each permitted partition. The occurrence $y$ in item 3 need not be arbitrary. We do not identify these two choices of terminal.

Corollary 7 is a necessary condition for an obstruction. It does not produce one. Assigning $i$ to $a$ would allow a later choice in (6) to discard it. Assigning it to $b$ would leave the change of label in item 2 uncontrolled. Even a solution of this remaining two-cover case would still leave larger families of covers and requests higher in the order. No reduction of those cases to this one is claimed.

### Companion notes

* [ER] *Preserving restrictions to terminal colours in the Medvedev uniqueness problem*, `ml-exact-restrictions.tex`.
* [OW] *Common terminals and simultaneous extensions in the Medvedev uniqueness problem*, `ml-opposite-witnesses.tex`.
* [CT] *A common terminal for successor requests in the Medvedev uniqueness problem*, `ml-common-terminal.tex`.

References are internal to the archive. The argument is a research draft and has not been independently refereed or formalized.
