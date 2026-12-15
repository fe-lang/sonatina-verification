# Substitution under an enclosing binding

A pass can rotate a join inside a function without knowing how callers use its entries. Exchanging two entries of the same type needs more information. In the [checked example](#when-can-a-pass-exchange-two-entries), the exact condition is \(k(8)=k(9)\), where \(k\) is the rest of the caller's computation. The two changes act at the **same hole**.

**Proposed optimizer interface.** Give a pass the selected occurrence and its original filler. Allow it to return either a structural rewrite valid in every compatible binding context, or a candidate justified for the observations induced by this context. Keep the original available for [whole-program selection](../../ARCHITECTURE.md#deriving-dependence-and-searching-for-realizations). Lean checks both operations for the label fragment below. Deriving the second kind of proof automatically from general IR code remains open.

## What does the hole accept?

For executable code, [Code.Focus](../../Sonatina/Sequent/Cut.lean#L159) fixes the selected term's resource, ordinary ports, label interface and specification. It reconstructs the original term and proves that plugging a replacement commutes with [deriving the binding tree](binding.md#where-the-witness-lives-in-the-ir). For each input, [agreement](../../Prelude/Container/Free.lean#L68) requires equal returns or identical requests with agreeing continuations for every possible reply. `Focus.replace` lifts this agreement through the context. The [nested reduction](../../Sonatina/Checks/Sequent.lean#L190) keeps the external query and result while reducing the [entry count](../../Sonatina/Checks/Sequent.lean#L210) from three to one.

The structural passes below operate on a **fixed frontier** of label occurrences. A rewrite of the projected tree alone supplies neither a replacement sequent nor evidence for its ordinary control flow and computations.

A [binding tree](../../Sonatina/Binding/Tree.lean#L73) has type `Tree Body F A`. The client supplies a family `Body` indexed by label interfaces. At each join the compiler stores two independent pieces of data.

| Data | Question it answers |
| --- | --- |
| [Partition of the frontier](../../Sonatina/Binding/Tree.lean#L24) | Which child owns this jump or binder occurrence? The frontier \(F\) numbers all leaf ports by signature, including hidden ones. Both partitions are bijections onto the sums of the child occurrences. |
| [Binding witness](binding.md#one-binary-join) | Which ports connect, and which exports and imports form the interface \(A\) that remains visible to the parent? This witness permits contraction and re-export. |

For example, a rotation replaces the intermediate interface of \((a\bullet b)\bullet c\) with that of \(a\bullet(b\bullet c)\). The [new partition](../../Sonatina/Binding/Tree.lean#L67) keeps every outer reference to a leaf meaningful across the change. The new binding comes from [cross-split](binding.md#generalization).

Let \(d:\mathrm{Tree}(T,Z)\), suppressing `Body`. A [position](../../Sonatina/Binding/Context.lean#L112) in \(d\) determines the required frontier \(F\) and interface \(A\). [Focusing](../../Sonatina/Binding/Context.lean#L125) computes

$$
\sum_{K:\mathrm{Context}(F,A,T,Z)}
\sum_{x:\mathrm{Tree}(F,A)}
  \mathrm{plug}(K,x) \equiv d .
$$

[Each frame](../../Sonatina/Binding/Context.lean#L24) retains the sibling, orientation, partition and actual binding. The equality reconstructs the syntax with those witnesses. A filler of the right type can be plugged in. The pass must separately justify the replacement. After replacing a subtree, select subsequent positions in the resulting tree.

## Interpreting a refill

For signature \(\psi\), write \(J,D\) for leaf jumps and binders and \(E,I\) for exports and outstanding imports. Assign destinations in \(Y\) to the binders and imports. The [interpretation](../../Sonatina/Binding/Tree.lean#L80) computes two operations

$$
\begin{aligned}
\mathrm{enter} &: (D\to Y)\to E\to Y,\\
\mathrm{jump} &: (D\to Y)\to(I\to Y)\to J\to Y.
\end{aligned}
$$

A sibling can jump into an export of the filler. A jump in the filler can escape to an entry supplied by the sibling. [Joining the interpretations](../../Sonatina/Binding/Tree.lean#L86) uses `expose` for the first operation and `left` and `right` for the second. Choosing \(Y=D+I\) and the two injections gives the [route](../../Sonatina/Binding/Tree.lean#L111) \(J+E\to D+I\). It selects one destination. It does not execute a body.

[Context.plugEval](../../Sonatina/Binding/Context.lean#L47) proves the [assembly square](../../ARCHITECTURE.md#what-a-verified-context-must-establish) for this interpretation by induction on the context. [Context.admissible](../../Sonatina/Binding/Context.lean#L80) uses the square to pull a test on interpreted wiring back to the filler. For an outer context \(H\), inner context \(K\) and tests \(\Delta\) on assembled syntax, [plugCompose and pullCompose](../../Sonatina/Binding/Context.lean#L62) also give

$$
\begin{aligned}
\llbracket K[x]\rrbracket &\equiv \llbracket K\rrbracket(\llbracket x\rrbracket),\\
(H\circ K)[x] &\equiv H[K[x]],\\
(H\circ K)^*\Delta &\simeq K^*(H^*\Delta).
\end{aligned}
$$

The last equation holds observation by observation. The first is a concrete case of [diagram substitution](../../ARCHITECTURE.md#open-diagrams-and-their-interpretation) for total label routing. A general interpretation of compact currying, payload computation and feedback would require further laws.

## How a structural pass reuses verification

A [Tree.Rewrite d](../../Sonatina/Binding/Rewrite.lean#L49) supplies a replacement with the same frontier and interface and three comparisons.

1. [Open wiring agreement](../../Sonatina/Binding/Congruence.lean#L26) compares both operations on pointwise equal assignments. The assignments may identify destinations. [Reassociated.substitute](../../Sonatina/Binding/Substitute.lean#L93) substitutes the three subtrees' entry maps and the enclosing import assignment into the rotation law. This gives a [rotation on arbitrary subtrees](../../Sonatina/Binding/Rewrite.lean#L78).
2. [Binder and caller lookup](../../Sonatina/Binding/Tree.lean#L117) preserve the leaf interface, body and local port at each occurrence. A route alone says nothing about code at the destination.
3. The [ordered sequence of leaves](../../Sonatina/Binding/Tree.lean#L129) agrees, including leaves with no label ports. [Changing such a body](../../Sonatina/Checks/Substitution.lean#L89) preserves all routes vacuously and fails this check.

Fix \(p:\mathrm{Partition}(F,G,T)\) and \(a:\mathrm{Tree}(F,A)\). [Rewrite.under](../../Sonatina/Binding/Rewrite.lean#L69) is a [dependent separating implication](../../ARCHITECTURE.md#dependent-separation-at-the-hole) in the algebra of interfaces. It quantifies over every compatible sibling and binding

$$
\prod_{B,Z}\prod_{w:\mathrm{Comp}(A,B,Z)}\prod_{b:\mathrm{Tree}(G,B)}
\mathrm{Rewrite}(a)\to\mathrm{Rewrite}(b)\to
\mathrm{Rewrite}(\mathrm{join}(p,w,a,b)).
$$

The result names the parent built with **this** split. [Congruence](../../Sonatina/Binding/Congruence.lean#L39) uses the entry comparison for one child to establish the import assignment required by the other. [Context.lift](../../Sonatina/Binding/Context.lean#L90) instantiates the wand up the path with the identity rewrite on each sibling. [Position.replaceTerm](../../Sonatina/Binding/Context.lean#L149) proves that the resulting term is precisely the context filled with the proposed replacement.

The compiler can now [transport the root proof](../../Sonatina/Binding/Pass.lean#L74). For protocol \(P\), write \(L_d=P.\mathrm{wire}(d.\mathrm{route})\). Given a rewrite from \(d\) to \(d'\) with induced polynomial comparison \(e\) and an existing lift \(h\), the result is

$$
h:\mathrm{Lift}(L_d,U,V)
\quad\longmapsto\quad
\sum_{h':\mathrm{Lift}(L_{d'},U,V)}
\mathrm{Above}(e,h,h').
$$

Here \(e\) is the [square with identity sides](../../Sonatina/Binding/Pass.lean#L67) induced by route agreement. The caller and provider specifications stay fixed. [Above.run](../../Prelude/Separation/Reindex.lean#L195) compares the resumption resource, result and dependent evidence for the same total returning provider. [Rewrite.verify](../../Sonatina/Binding/Pass.lean#L79) reuses the caller's dependent separating implication in the **runtime** resource algebra. The label split alone grants no ownership.

[Tree.Pass](../../Sonatina/Binding/Pass.lean#L26) maps each input \(d\) to a `Rewrite d`. [A client](../../Sonatina/Checks/Substitution.lean#L13) can select a subtree, run a pass there and request proof transport at the root.

```lean
def selection : whole.Position localGrade OpenBinding.root := .right (.left .here)
def change : whole.Rewrite := Tree.Pass.rotate.within selection
def moved := change.transport request original
```

`rotate` keeps an ineligible root unchanged. `sequence` applies the second pass to the first result. `bottomUp` visits each input node once, applying the pass after its children. [Two traversals](../../Sonatina/Checks/Substitution.lean#L80) exercise rotations at parents of changed subtrees. Pass composition needs the comparisons and endpoints. It requires no log of primitive edits.

## When can a pass exchange two entries?

The [enclosing program](../../Sonatina/Checks/Enclosing.lean#L32) is \(D\bullet(X\bullet S)\) with \(X=(A\bullet B)\bullet C\). Its [internal binding](binding.md#verification-of-an-open-rotation) hides \(A\) and exposes \(B,C\). Sibling \(S\) calls \(B\), supplies a destination for all three escaping jumps and leaves \(B,C\) exposed. The outer caller \(D\) uses both. The label interface at the root is closed.

Each test starts at a jump. The provider reads the selected body's word from the tree. The caller retains an exclusive cell containing 7 and adds 7 to the reply. The bodies of \(B,C,S\) return 1, 2 and 3 respectively.

| Starting jump | Original | Rotate inside \(X\) | Exchange the exports of \(X\) |
| --- | ---: | ---: | ---: |
| \(S\) into \(X\) | 8 | 8 | 9 |
| First jump of \(D\) | 8 | 8 | 9 |
| Second jump of \(D\) | 9 | 9 | 8 |
| Escape from \(A\), \(B\) or \(C\) | 10 | 10 | 10 |

For the rotation, [lookup](../../Sonatina/Checks/Substitution.lean#L49) reads the body from the changed tree. [verified](../../Sonatina/Checks/Substitution.lean#L54) compares the dependent results at **every** source using the existing provider proof, including a receipt identifying the caller.

The exchange [preserves every jump inside the filler](../../Sonatina/Checks/Enclosing.lean#L79). The sibling's call alone [refutes a lift at the original contract](../../Sonatina/Checks/Enclosing.lean#L141). Suppose instead that the surrounding computation consumes the answer through a fixed pure continuation \(k:\mathbb N\to Y\). The [tests](../../Sonatina/Checks/Continuation.lean#L29) report the value of \(k\) for every starting jump. For this family,

$$
 D\bullet(X\bullet S)\simeq_{\Delta_k} D\bullet(X_{\mathrm{swap}}\bullet S)
 \quad\Longleftrightarrow\quad k(8)=k(9).
$$

[Necessity](../../Sonatina/Checks/Continuation.lean#L34) follows by testing the sibling. For [sufficiency](../../Sonatina/Checks/Continuation.lean#L83), every affected call exchanges 8 and 9. The equation constructs a [new lift](../../Sonatina/Checks/Continuation.lean#L71). It preserves the frame and caller receipt and establishes the postcondition on \(k\)'s result. [Candidate.refill](../../Sonatina/Checks/Continuation.lean#L87) applies this proof at the selected hole. For example, \(k(n)=(n=10)\) distinguishes escaping jumps and admits the exchange. Returning the word itself excludes it.

The equation is a small, exact specification for **this candidate and these tests**. Giving the optimizer a proof that \(k\) satisfies it suffices. A change to \(k\), to the tested inputs or to the visible effects requires checking that premise again.

## A proposed interface for context-dependent rules

After focusing \(d\) into \(K[x]\), a rule proposing \(x'\) should expose a condition \(C\) and a proof

$$
\mathrm{sound}: C \longrightarrow x \simeq_{K^*\Delta} x'.
$$

For the exchange rule, \(C\) is the equation on \(k\). A rule needs only sufficiency. Necessity tells us that this particular rule misses no legal exchange in the example. The analysis of the surrounding code supplies \(c:C\). The [candidate constructor](../../Sonatina/Core/Choice.lean#L33) takes the factor, \(x'\) and \(\mathrm{sound}(c)\) and returns a candidate for \(d\) under \(\Delta\). The [selector](../../Sonatina/Core/Choice.lean#L60) can compare that whole term with the original. An unresolved condition leaves the original available.

This separates the part of a transformation that can propose the new code from the part that must inspect its callers. In a verified command language, constructing \(x'\) must also discharge the [admission requirements](../../ARCHITECTURE.md#what-a-verified-context-must-establish) of that assembly. The exchange check supplies its lift explicitly.

## Limits and implementation obligations

- The structural rule covers fixed exterior indices. Even a predicate asking whether the left child is a join [can fail after rotation](../../Sonatina/Checks/Substitution.lean#L70). A syntax-dependent admission needs its own transport law. A change of boundary needs [a comparison of both assemblies](../../ARCHITECTURE.md#changing-the-boundary-of-a-shared-entry).
- Frontier occurrences and the destination types quantified by `Tree.Agrees` use the signature universe so that destinations can be occurrences themselves. Evaluation permits a separate result universe. A [polymorphic client](../../Sonatina/Checks/Universes.lean#L200) separates body, resource, payload, response and proof levels.
- A selected edit rebuilds joins along the path and reuses the siblings. A traversal's visit count excludes the work of each rotation, lookup and proof. Measure the cost of permutations, repeated lookup and retained evidence in `Type` before fixing a storage format.
- The exchange example dispatches once. Deriving its condition from an executable continuation remains open. The [sequent rules](sequents.md) support external requests and forward composition. General label cycles still need an account of repeated visits and divergence.
