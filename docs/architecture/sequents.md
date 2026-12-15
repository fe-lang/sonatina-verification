# The sequent language

The [core design brief](../../CHARTER.md#core-design-brief) calls for syntax expressed in dependent separation logic. Sonatina represents a command as a **cut** connecting a producer to a consumer of the same type. The context lists every open port. At a binary node, a proof of separation routes each occurrence to one child. That proof carries information even when the types on two ports coincide.

Consider two inputs of type A and a continuation κ that accepts a pair. These commands differ in the routing of the first pair alone.

```text
⟨(x,y) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(y,x) | κ⟩
⟨(y,x) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(x,y) | κ⟩
```

If x is 0, y is 7 and κ returns the first field, the answers are 7 and 0. An optimizer removing the outer cut has to preserve the order in each case. The [Lean terms](../../Sonatina/Checks/Sequent.lean#L63) use `var` for both inputs.

## Judgments and rules

A [type](../../Sonatina/Sequent.lean#L22) is an atom or a tensor. A context `Γ : List (Port Atom)` records a `prd A` for each free value and a `cns A` for each free continuation. A predicate on contexts assigns a type to each Γ. An inhabitant of that type is the term itself. The following [seven rules](../../Sonatina/Sequent.lean#L44) define the three judgments, each quantified over its types and contexts.

```text
Producer, Consumer : Ty → Pred Ctx
Command            : Pred Ctx

var      : Producer A [prd A]
mu       : Command (cns A :: Γ) → Producer A Γ
pair     : (Producer A ∗ Producer B) Γ → Producer (A ⊗ B) Γ

covar    : Consumer A [cns A]
muTilde  : Command (prd A :: Γ) → Consumer A Γ
split    : Command (prd A :: prd B :: Γ) → Consumer (A ⊗ B) Γ

cut      : (Producer A ∗ Consumer A) Γ → Command Γ
```

The singleton indices of `var` and `covar` implement Rouvoet's `Own [x]`, exact ownership of one occurrence. His context extension `(Δ ⊢ P) Γ = P (Δ ++ Γ)` prefixes the body's context with the occurrences bound by the rule. The producer `mu` binds the continuation that will receive its result. The consumer `muTilde` binds its incoming value. The consumer `split` binds both fields of an incoming tensor. The type A in `cut` describes the internal connection, so only the free occurrences of its children appear in Γ.

## How a split routes occurrences

A [split witness](../../Sonatina/Binding.lean#L21) partitions a context into two subsequences, preserving the order within each. For the [disjoint list algebra](../../Sonatina/Binding.lean#L86), [separating conjunction](../../Prelude/Separation.lean#L123) expands to

$$
(P \ast Q)(\Gamma) =
\sum_{\Gamma_1,\Gamma_2}\;
\sum_{w:\mathrm{Split}(\Gamma_1,\Gamma_2,\Gamma)}
P(\Gamma_1)\times Q(\Gamma_2).
$$

This is the polynomial structure of a **formation rule**. At a fixed Γ the expression is polynomial in P and Q. Each choice of subcontexts and witness gives a shape with two positions, one for a P term and one for a Q term at their respective subcontexts. Lean's recursive constructors store the left term, witness and right term as separate arguments because the nested occurrence in `Star` involves locally bound type indices. The [introduction rules](../../Sonatina/Sequent.lean#L61) take the conjunction directly and unpack it.

In the [example](../../Sonatina/Checks/Sequent.lean#L52), Γ is `[prd A, prd A, cns (A ⊗ A)]`. The outer cut sends the first two occurrences left and κ right. Inside its left child, both of the following witnesses split `[prd A, prd A]` into two singletons.

| Witness at the pair | First occurrence x | Second occurrence y | Pair delivered |
| --- | --- | --- | --- |
| `left (right nil)` | left field | right field | (x,y) |
| `right (left nil)` | right field | left field | (y,x) |

The `split` consumer binds the fields in the order delivered. Its body pairs them in reverse order, so the second command's two swaps cancel. The [EVM example](../../SonatinaExamples/Branch/Source.lean#L60) uses the same routing decision for two words. Its command passes a flag and the ordered words to a continuation. The [environment](../../SonatinaExamples/Branch/Source.lean#L56) supplies the literals and implements selection.

## Substitution and cut reduction

A [simultaneous substitution](../../Sonatina/Sequent.lean#L76) `Sub Γ Δ` supplies one replacement for each occurrence of Γ. The replacements together use exactly Δ. A value occurrence takes a producer and a continuation occurrence takes a consumer.

```text
Sub []        = Emp
Sub (x :: xs) = Term x ∗ Sub xs

Command.subst : Command Γ → Sub Γ Δ → Command Δ
```

[Substitution](../../Sonatina/Sequent.lean#L101) proceeds through all three judgments. Under each binder it [maps fresh occurrences to themselves](../../Sonatina/Sequent.lean#L81). At a pair or cut, [Sub.divide](../../Sonatina/Sequent.lean#L89) follows the node's witness and regroups the replacements into two substitutions and a split of Δ. [Reassociation](../../Sonatina/Binding.lean#L131) preserves the injections of all three constituent contexts, including repeated types.

[Command.reduce](../../Sonatina/Sequent.lean#L135) contracts one root cut between a `pair` producer and a `split` consumer. Other roots stay intact.

```text
⟨(p,q) | split (u,v). c⟩   ↦   c[p/u, q/v]
```

The [construction](../../Sonatina/Sequent.lean#L120) combines the paired producers with the identity substitution for the remaining occurrences of c. Reassociation changes `(p ∗ q) ∗ id` into `p ∗ (q ∗ id)`, the order required by the body. The type `Command Γ → Command Γ` preserves the outer context for every body.

## Execution and verification

The [pure interpreter](../../Sonatina/Sequent.lean#L152) interprets atoms as values and tensors as pairs. An environment assigns a value to each `prd A` and a function from values of A to answers to each `cns A`. At a cut, the interpreter [partitions the environment](../../Sonatina/Binding.lean#L56) by the cut witness and runs the producer with the consumer as its continuation. A pair similarly partitions the environment and evaluates its left producer first.

For **behavioral verification**, fix an interpretation `V` of atoms and an answer type `O`. The [observable interface](../../Sonatina/Sequent.lean#L174) of a command `c : Command Γ` has environments as shapes and answers as responses. A [dependent specification](../../Prelude/Container/Section.lean#L68) `S` over that interface says which environments are admissible and what the answer must satisfy.

Write \(c \models S\) to say that **command \(c\) realizes specification \(S\)**. In Lean this is `Container.Evidence S (c.run V O)`. Applying the [definition of evidence](../../Prelude/Container/Section.lean#L125) to the [interpreter](../../Sonatina/Sequent.lean#L166) gives

$$
c \models S
\;:=\;
\prod_{\rho:\mathrm{Env}(\Gamma)}
\prod_{h:S.\mathrm{Pre}(\rho)}
S.\mathrm{Post}(\rho,h,\mathrm{run}(c,\rho)).
$$

The proof must work for every admission \(h\), even when the same environment has several admissions with different postconditions.

Lean checks three claims for the running example.

1. [One swap and two swaps](../../Sonatina/Checks/Sequent.lean#L118) yield the exact terms on the right of the opening reductions.
2. [Both reductions preserve the answer](../../Sonatina/Checks/Sequent.lean#L124) for every interpretation of atoms, answer type, input pair and continuation. The [wrong order](../../Sonatina/Checks/Sequent.lean#L144) provably fails on 0 and 7.
3. For one swap, [proof transport](../../Sonatina/Checks/Sequent.lean#L135) works for any such specification. Given an admission h for environment ρ, [reindexing](../../Prelude/Container/Section.lean#L160) transports the postcondition along the equality of answers, keeping ρ and h fixed. A [client](../../Sonatina/Checks/Universes.lean#L94) checks independent universe levels for type codes, values, answers, admissions and postconditions.

The [verified refill rule](verification.md#refilling-a-command) reuses existing evidence for a factored command when the replacement preserves the answer in every admitted environment.

## Engineering limits and proof obligations

**Cost.** Each binary node stores one choice per free occurrence at that node. Substitution can revisit long partitions at successive nodes. The [identity substitution](../../Sonatina/Sequent.lean#L84) on \(n\) occurrences constructs one left choice followed by [a right choice for each remaining occurrence](../../Sonatina/Binding.lean#L46) at each step. Its explicit splits contain \(n(n+1)/2\) choices. A useful implementation test is to measure wide contexts and check whether the unchanged suffix can remain implicit.

**Semantic substitution.** For arbitrary c, prove when substituting p and q agrees with evaluating both producers and extending the body's environment. Start with value operands and prove the law under each binder. An effectful extension must account for order. In the first command, replacing x and y by computations that publish writes could reverse the writes after reduction. The [dependent separating rule for an interaction](../notes/resource-polynomials.md) offers a way to express the continuation's obligation.

**Scope.** The seven rules enforce linear use of syntactic occurrences. Open problems for this syntax include heap separation, sharing, feedback, an interpretation in \(\mathrm{Int}(\mathrm{Poly}_\star)\) and a compositional derivation of behavioral specifications.

## Sources

- A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft dissertation (2021), §4.2 pp. 72–74 and §4.5 pp. 82–86. The co-de Bruijn encoding, two equal-typed occurrences, predicate presentation and environment splitting come from these sections.
- Schuster, Müller, Ostermann and Brachthäuser, [*Compiling Classical Sequent Calculus to Stock Hardware: The Duality of Compilation*](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf#page=6), OOPSLA 2025, extended report §2.1 Figs. 1–2 and §§2.2.1–2.2.2. The three judgments come from their sequent calculus. Their known constructor/case reduction substitutes named arguments. Sonatina specializes to linear tensors and defines simultaneous substitution for terms.
- C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/abs/2604.01303v1), arXiv:2604.01303v1 (2026), §5.1 Definition 5.1. The postcondition depends on the evidence admitting the input.
