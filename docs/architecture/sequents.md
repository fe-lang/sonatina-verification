# The sequent language

The [core design brief](../../CHARTER.md#core-design-brief) calls for syntax expressed in dependent separation logic. Sonatina represents a command as a **cut** connecting a producer to a consumer of the same type. Its context lists the free inputs. Its result type gives the single output. At each binary node a witness routes every input to exactly one child, even when several inputs have the same type.

Consider two commands that differ only in the routing of their first pair. Here κ marks the result of the command.

```text
⟨(x,y) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(y,x) | κ⟩
⟨(y,x) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(x,y) | κ⟩
```

A caller that projects the first field receives y in the first case and x in the second. An optimizer removing the outer cut has to preserve the order in each case. The [Lean terms](../../Sonatina/Checks/Sequent.lean#L32) use `var` for both inputs.

## Judgments and rules

The [type grammar](../../Sonatina/Sequent.lean#L22) and [value interpretation](../../Sonatina/Sequent.lean#L124) are fixed by the language.

| Type | Lean syntax | Values |
| --- | --- | --- |
| \(1\) | `.one` | The unique unit value |
| \(A \otimes B\) | `.tensor A B` | A pair containing both values |
| \(A \oplus B\) | `.sum A B` | A left value of A or a right value of B |

For example, \(1 \oplus 1\) has two distinguishable values. The caller can supply them and distinguish them in a result. The seven term rules can route such inputs and pair them. Constructing unit, injecting into a sum and choosing a branch inside the calculus are [open work](../../ROADMAP.md#1-compose-verified-ir-terms).

The [context](../../Sonatina/Sequent.lean#L27) is `List Ty`. A predicate on contexts assigns a type to each Γ. An inhabitant of that type is the term itself. The [three judgments](../../Sonatina/Sequent.lean#L37) distinguish the type A at a connection from the result R delivered to the caller.

```text
Producer : Ty → Pred Ctx
Consumer : Ty → Ty → Pred Ctx
Command  : Ty → Pred Ctx

var      : Producer A [A]
mu       : Command A Γ → Producer A Γ
pair     : (Producer A ∗ Producer B) Γ → Producer (A ⊗ B) Γ

covar    : Consumer A A []
muTilde  : Command R (A :: Γ) → Consumer A R Γ
split    : Command R (A :: B :: Γ) → Consumer (A ⊗ B) R Γ

cut      : (Producer A ∗ Consumer A R) Γ → Command R Γ
```

The singleton context of `var` implements Rouvoet's `Own [A]`. His context extension `(Δ ⊢ P) Γ = P (Δ ++ Γ)` explains why `muTilde` prefixes the body with one input and `split` prefixes it with two.

Sonatina specializes the producer, consumer and command judgments of [Schuster et al.](#sources) to a single output. The consumer `covar` forwards its argument directly to that output, so its input context is empty and its two type indices agree. A cut connects the producer to the consumer at A and inherits R from the consumer. The rule `mu` makes the result of a command available as a producer with the same inputs. To [feed a command to another consumer](../../Sonatina/Checks/Universes.lean#L93), form `Command.cut (.mu d) w k`. The witness w distributes the inputs between d and k.

## How a split routes occurrences

A [split witness](../../Sonatina/Binding.lean#L21) partitions a context into two subsequences, preserving the order within each. For the [disjoint list algebra](../../Sonatina/Binding.lean#L86), [separating conjunction](../../Prelude/Separation.lean#L123) expands to

$$
(P \ast Q)(\Gamma) =
\sum_{\Gamma_1,\Gamma_2}\;
\sum_{w:\mathrm{Split}(\Gamma_1,\Gamma_2,\Gamma)}
P(\Gamma_1)\times Q(\Gamma_2).
$$

This is the polynomial structure of a **formation rule**. At a fixed Γ the expression is polynomial in P and Q. Each choice of subcontexts and witness gives a shape with two positions, one for a P term and one for a Q term at their respective subcontexts. Lean's recursive constructors store the left term, witness and right term as separate arguments because the nested occurrence in `Star` involves locally bound type indices. The [introduction rules](../../Sonatina/Sequent.lean#L54) take the conjunction directly and unpack it.

In the [example](../../Sonatina/Checks/Sequent.lean#L28), the complete judgment is `Command (A ⊗ A) [A, A]`. The outer cut sends both inputs to the producer. The consumer binds the resulting fields locally. Inside the producer, these two witnesses each split `[A, A]` into two singletons.

| Witness at the pair | First occurrence x | Second occurrence y | Pair delivered |
| --- | --- | --- | --- |
| `left (right nil)` | left field | right field | (x,y) |
| `right (left nil)` | right field | left field | (y,x) |

The `split` consumer binds the fields in the order delivered. Its body pairs them in reverse order, so the second command's two swaps cancel. The [EVM example](../../SonatinaExamples/Branch/Source.lean#L48) uses the same routing decision for two references to literals. The [caller](../../SonatinaExamples/Branch/Source.lean#L39) selects the reference and reads the corresponding literal.

## Substitution and cut reduction

A [simultaneous substitution](../../Sonatina/Sequent.lean#L61) `Sub Γ Δ` supplies one producer for each input of Γ. The producers together use exactly Δ.

```text
Sub []       = Emp
Sub (A :: Γ) = Producer A ∗ Sub Γ

Command.subst : Command R Γ → Sub Γ Δ → Command R Δ
```

[Substitution](../../Sonatina/Sequent.lean#L86) proceeds through all three judgments. It passes through `mu` unchanged. It [maps fresh inputs to themselves](../../Sonatina/Sequent.lean#L66) once under `muTilde` and twice under `split`. At a pair or cut, [Sub.divide](../../Sonatina/Sequent.lean#L74) follows the node's witness and regroups the replacements into two substitutions and a split of Δ. [Reassociation](../../Sonatina/Binding.lean#L131) preserves the injections of all three constituent contexts, including repeated types.

[Command.reduce](../../Sonatina/Sequent.lean#L120) contracts one root cut between a `pair` producer and a `split` consumer. Other roots stay intact.

```text
⟨(p,q) | split (u,v). c⟩   ↦   c[p/u, q/v]
```

The [construction](../../Sonatina/Sequent.lean#L105) combines the paired producers with the identity substitution for the remaining inputs of c. Reassociation changes `(p ∗ q) ∗ id` into `p ∗ (q ∗ id)`, the order required by the body. The type `Command R Γ → Command R Γ` preserves both the context and the result type.

## Execution and verification

An [environment](../../Sonatina/Sequent.lean#L129) supplies one value per input in order. The [pure interpreter](../../Sonatina/Sequent.lean#L132) gives the judgments these meanings.

```text
Producer A Γ   → Env Γ → Val A
Consumer A R Γ → Env Γ → Val A → Val R
Command R Γ    → Env Γ → Val R
```

At a cut the witness [partitions the environment](../../Sonatina/Binding.lean#L56) into \((\rho_p,\rho_k)\). The result is `k.run ρk (p.run ρp)`. An external caller can apply an observer \(f:\mathrm{Val}(R)\to O\) to that result. The observer's answer type O can differ from the IR result type.

The [interaction](../../Sonatina/Sequent.lean#L151) for a producer or command has environments as shapes and values of the result type as responses. A [dependent specification](../../Prelude/Container/Section.lean#L68) S states which environments are admissible and what the result must satisfy. Write \(c \models S\) for [evidence](../../Prelude/Container/Section.lean#L125) of satisfaction, `Container.Evidence S c.run`.

$$
c \models S
\;:=\;
\prod_{\rho:\mathrm{Env}(\Gamma)}
\prod_{h:S.\mathrm{Pre}(\rho)}
S.\mathrm{Post}(\rho,h,\mathrm{run}(c,\rho)).
$$

The proof must work for every admission \(h\), even when the same environment has several admissions with different postconditions.

### Why substitution preserves the answer

For \(s:\mathrm{Sub}(\Gamma,\Delta)\), [`Sub.env`](../../Sonatina/Sequent.lean#L173) interprets replacements in an environment for Δ to obtain one for Γ. [Dividing the substitution](../../Sonatina/Sequent.lean#L227) and interpreting each part gives the same two environments as interpreting first and partitioning at the original split. [Reassociation](../../Sonatina/Binding.lean#L166) preserves the inputs of all three children.

The substitution laws for [producers](../../Sonatina/Sequent.lean#L261), [consumers](../../Sonatina/Sequent.lean#L271) and [commands](../../Sonatina/Sequent.lean#L282) follow by mutual induction. For commands the equation is

$$
\mathrm{run}(d,\mathrm{env}(s,\rho))=\mathrm{run}(d[s],\rho).
$$

Applying this law to the paired operands and the identity on the remaining inputs proves [result preservation](../../Sonatina/Sequent.lean#L319) for one root reduction. Every observer therefore sees the same answer. [Proof transport](../../Sonatina/Sequent.lean#L328) keeps the same environment and admission. The [swap checks](../../Sonatina/Checks/Sequent.lean#L72) identify the exact reducts and [refute a wrong order](../../Sonatina/Checks/Sequent.lean#L82). A [nested example](../../Sonatina/Checks/Sequent.lean#L126) exercises all three binder forms while retaining a third input.

The [verified refill rule](verification.md#refilling-a-command) reuses existing evidence for a factored command when the replacement preserves the result in every admitted environment.

## Engineering limits and proof obligations

**Cost.** Each binary node stores one choice per free occurrence at that node. Substitution can revisit long partitions at successive nodes. The [identity substitution](../../Sonatina/Sequent.lean#L69) on \(n\) occurrences constructs one left choice followed by [a right choice for each remaining occurrence](../../Sonatina/Binding.lean#L46) at each step. Its explicit splits contain \(n(n+1)/2\) choices. A useful implementation test is to measure wide contexts and check whether the unchanged suffix can remain implicit.

**Effects.** The substitution theorem assumes pure, total execution. Substituting producers that publish writes into a body that uses their values in reverse order could reverse the writes. An effectful extension must justify any such change of order.

**Scope.** The seven rules enforce linear use of syntactic occurrences. Open problems for this syntax include heap separation, sharing, feedback, an interpretation in \(\mathrm{Int}(\mathrm{Poly}_\star)\) and extending the [pure cut rule](verification.md#verifying-a-pure-cut) to all formation rules.

## Sources

- A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft dissertation (2021), §4.2 pp. 72–74 and §4.5 pp. 82–86. The co-de Bruijn encoding, two equal-typed occurrences, predicate presentation and environment splitting come from these sections.
- Schuster, Müller, Ostermann and Brachthäuser, [*Compiling Classical Sequent Calculus to Stock Hardware: The Duality of Compilation*](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf#page=6), OOPSLA 2025, extended report §2.1 Figs. 1–2 and §§2.2.1–2.2.2. The three judgments come from their sequent calculus. Their known constructor/case reduction substitutes named arguments. Sonatina uses a single result and defines simultaneous substitution for free inputs.
- C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/abs/2604.01303v1), arXiv:2604.01303v1 (2026), §5.1 Definition 5.1. The postcondition depends on the evidence admitting the input.
