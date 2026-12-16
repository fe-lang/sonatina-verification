# The sequent language

The [core design brief](../../CHARTER.md#core-design-brief) calls for syntax expressed in dependent separation logic. Sonatina represents a command as a **cut** connecting a producer to a consumer of the same type. The command's context lists its single output first, followed by its free inputs. At each pair and cut a witness routes every input to exactly one child, even when several inputs have the same type.

Consider two commands that differ only in the routing of their first pair. Here κ marks the result of the command.

```text
⟨(x,y) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(y,x) | κ⟩
⟨(y,x) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(x,y) | κ⟩
```

A caller that projects the first field receives y in the first case and x in the second. An optimizer removing the outer cut has to preserve the order in each case. The Lean terms ([`Exchange.program`](../../Sonatina/Checks/Sequent.lean)) use `var` for both inputs.

## Judgments and rules

The type grammar ([`Ty`](../../Sonatina/Sequent.lean)) and value interpretation ([`Val`](../../Sonatina/Sequent.lean)) are fixed by the language.

| Type | Lean syntax | Values |
| --- | --- | --- |
| \(1\) | `.one` | The unique unit value |
| \(A \otimes B\) | `.tensor A B` | A pair containing both values |
| \(A \oplus B\) | `.sum A B` | A left value of A or a right value of B |

For example, \(1 \oplus 1\) has two distinguishable values. A producer chooses a side by injecting unit. A consumer can select an arm by inspecting that tag.

The context ([`Ctx`](../../Sonatina/Sequent.lean)) is `List Ty`. A predicate on contexts assigns a type to each list. An inhabitant of that type is the term itself. The three judgments ([`Producer`](../../Sonatina/Sequent.lean), [`Consumer`](../../Sonatina/Sequent.lean), [`Command`](../../Sonatina/Sequent.lean)) determine how to read the list.

- `Producer A Γ` uses the inputs Γ to supply a value of type A.
- `Consumer A (R :: Δ)` accepts a value of type A and uses the inputs Δ to deliver a result of type R.
- `Command (R :: Θ)` uses the inputs Θ to deliver a result of type R. The cut connects the two terms at A internally.

```text
Producer : Ty → Pred Ctx
Consumer : Ty → Pred Ctx
Command  : Pred Ctx

var      : Producer A [A]
mu       : Command (A :: Γ) → Producer A Γ
unit     : Producer 1 []
inl      : Producer A Γ → Producer (A ⊕ B) Γ
inr      : Producer B Γ → Producer (A ⊕ B) Γ
pair     : (Producer A ∗ Producer B) Γ → Producer (A ⊗ B) Γ

covar    : Consumer A [A]
muTilde  : Command (R :: A :: Γ) → Consumer A (R :: Γ)
dropUnit : Command (R :: Γ) → Consumer 1 (R :: Γ)
caseSum  : Consumer A (R :: Γ) → Consumer B (R :: Γ) → Consumer (A ⊕ B) (R :: Γ)
split    : Command (R :: A :: B :: Γ) → Consumer (A ⊗ B) (R :: Γ)

cut      : (Producer A ∗ (fun Δ => Consumer A (R :: Δ))) Θ → Command (R :: Θ)
```

The singleton context of `var` implements Rouvoet's `Own [A]`. Sonatina applies his context extension `(Δ ⊢ P) Γ = P (Δ ++ Γ)` to the input tail with `P Γ = Command (R :: Γ)`. The body of `muTilde` gains one input immediately after R. The body of `split` gains two in field order, A then B.

Sonatina specializes the producer, consumer and command judgments of [Schuster et al.](#sources) to a single output. The consumer `covar` forwards its argument directly to that output. Its context `[A]` contains only the result. The rule `mu` exposes the head of a command's context as the type supplied by a producer and leaves its input tail intact. To feed a command to another consumer ([`observeCut`](../../Sonatina/Checks/Universes.lean)), form `Command.cut (.mu d) w k`. The witness w distributes the inputs between d and k.

### When do two subterms use the same inputs?

The rules distinguish three ways of using the context. Rouvoet defines empty closure and ordinary pointwise connectives alongside separation (dissertation §4.4, pp. 79–80). We use these distinctions as follows.

- **Empty context.** Producing the sole value of \(1\) needs no input. Its consumer `dropUnit d` receives that value and continues as d with all of Γ. The rule applies only to unit.
- **Separated inputs.** Both producers in a pair run. The separating conjunction partitions Γ between them. At a cut the same connective partitions the input tail Θ between the producer and the consumer, keeping the result R fixed.
- **Alternative uses.** Injecting a payload leaves its support unchanged. The two arms of [`Consumer.caseSum`](../../Sonatina/Sequent.lean) share the entire context `R :: Γ`. Their premise is the pointwise product `Consumer A (R :: Γ) × Consumer B (R :: Γ)`. The interpreter ([`Consumer.run`](../../Sonatina/Sequent.lean)) gives the entire retained environment and the payload to the selected arm alone.

The Data-L rule of Schuster et al. (§2.1, Fig. 2) gives each clause a common surrounding context and its own constructor arguments. Sonatina represents each arm as a consumer. To bind the payload in a command, use the existing `muTilde` rule. For example, a conditional on \(1 \oplus 1\) with bodies d and e needs only `caseSum (dropUnit d) (dropUnit e)`.

## How a split routes occurrences

A split witness ([`Split`](../../Sonatina/Binding.lean)) partitions a context into two subsequences, preserving the order within each. For the disjoint list algebra ([`Split.disjoint`](../../Sonatina/Binding.lean)), separating conjunction ([`PRSA.Star`](../../Prelude/Separation.lean)) expands to

$$
(P \ast Q)(\Gamma) =
\sum_{\Gamma_1,\Gamma_2}\;
\sum_{w:\mathrm{Split}(\Gamma_1,\Gamma_2,\Gamma)}
P(\Gamma_1)\times Q(\Gamma_2).
$$

This is the polynomial structure of a **formation rule**. At a fixed Γ the expression is polynomial in P and Q. Each choice of subcontexts and witness gives a shape with two positions, one for a P term and one for a Q term at their respective subcontexts. Lean's recursive constructors store the left term, witness and right term as separate arguments because the nested occurrence in `Star` involves locally bound type indices. The introduction rules ([`Sequent.pair`](../../Sonatina/Sequent.lean), [`Sequent.cut`](../../Sonatina/Sequent.lean)) take the conjunction directly and unpack it.

At a cut the right predicate is `fun Δ => Consumer A (R :: Δ)`. The constructor stores `w : Split Γ Δ Θ`. Extending w to the full command context gives `.right w : Split Γ (R :: Δ) (R :: Θ)` because the consumer always supplies the result. For example, cutting `var` against `covar` gives `Command [A, A]` with tail witness `.left .nil`. On the full list, `.right (.left .nil)` keeps the output with the consumer and sends the input to the producer. An arbitrary split of `[A, A]` into singletons would also admit `.left (.right .nil)`, sending the output occurrence to the producer as an input. Splitting only the tail rules this out ([`misplacedCannotBeCut`](../../Sonatina/Checks/Sequent.lean)).

In the pair example ([`Exchange.send`](../../Sonatina/Checks/Sequent.lean)), the complete judgment is `Command [A ⊗ A, A, A]`. The outer cut sends both inputs to the producer. The consumer binds the resulting fields locally. Inside the producer, both occurrences of `[A, A]` are inputs, so both splits into singletons are available.

| Witness at the pair | First occurrence x | Second occurrence y | Pair delivered |
| --- | --- | --- | --- |
| `left (right nil)` | left field | right field | (x,y) |
| `right (left nil)` | right field | left field | (y,x) |

The `split` consumer binds the fields in the order delivered. Its body pairs them in reverse order, so the second command's two swaps cancel. In the conditional exchange ([`Hole.branch`](../../Sonatina/Checks/Hole.lean)), a cut gives the flag to the producer and both fields to the case consumer. Each arm uses both fields, with a different split at the pair.

## Substitution and cut reduction

A simultaneous substitution ([`Sub`](../../Sonatina/Sequent.lean)) `Sub Γ Δ` is iterated separating conjunction ([`Stars`](../../Sonatina/Resources/IteratedSeparation.lean)) specialized to `Producer`. It supplies one producer for each input of Γ. The producers together use exactly Δ.

```text
Sub Γ Δ = Stars Producer Γ Δ

Command.subst : Command (R :: Γ) → Sub Γ Δ → Command (R :: Δ)
```

At the empty list, `Stars` lifts the unit witness `Emp` to the universe of the conjunction. At a nonempty list, `Sub (A :: Γ)` unfolds to `Producer A ∗ Sub Γ`.

Substitution ([`Producer.subst`](../../Sonatina/Sequent.lean)) proceeds through all three judgments. It passes through `mu`, either injection and `dropUnit` unchanged. For a case ([`Consumer.subst`](../../Sonatina/Sequent.lean)), it supplies the same substitution to both arms. It maps fresh inputs to themselves ([`Sub.lift`](../../Sonatina/Sequent.lean)) once under `muTilde` and twice under `split`. At a pair or cut, [`Sub.divide`](../../Sonatina/Sequent.lean) follows the node's witness and regroups the replacements into two substitutions and a split of Δ. Reassociation ([`Split.assocPreserves`](../../Sonatina/Binding.lean)) preserves the injections of all three constituent contexts, including repeated types.

[`Command.reduce`](../../Sonatina/Sequent.lean) contracts one principal cut at the root. Other roots stay intact.

```text
⟨unit    | dropUnit d⟩     ↦   d
⟨inl p   | caseSum l r⟩    ↦   ⟨p | l⟩
⟨inr q   | caseSum l r⟩    ↦   ⟨q | r⟩
⟨(p,q)   | split (u,v). c⟩ ↦   c[p/u, q/v]
```

The unit step in [`meet`](../../Sonatina/Sequent.lean) uses the left unit law to put d in the outer context. All inputs ([`Split.partitionEmptyLeft`](../../Sonatina/Binding.lean)) reach d. Each sum step ([`selectArms`](../../Sonatina/Checks/Sequent.lean)) keeps the original split and leaves a cut connecting the payload to its consumer. The tensor step in [`meet`](../../Sonatina/Sequent.lean) combines the two producers with the identity substitution for the remaining inputs of c. Reassociation changes `(p ∗ q) ∗ id` into `p ∗ (q ∗ id)`, the order required by the body. Each step preserves the whole context.

## Execution and verification

An environment ([`Env`](../../Sonatina/Sequent.lean)) supplies one value per input in order. The pure interpreter ([`Producer.run`](../../Sonatina/Sequent.lean), [`Consumer.run`](../../Sonatina/Sequent.lean), [`Command.run`](../../Sonatina/Sequent.lean)) gives the judgments these meanings.

```text
Producer A Γ        → Env Γ → Val A
Consumer A (R :: Γ) → Env Γ → Val A → Val R
Command (R :: Γ)    → Env Γ → Val R
```

Lean uses [`Ctx.withResult`](../../Sonatina/Sequent.lean) to state these recursive definitions for an arbitrary list index. Every consumer and command constructor supplies a nonempty list, so the result and inputs are available in each case.

At a cut the witness partitions the environment ([`Split.partition`](../../Sonatina/Binding.lean)) into \((\rho_p,\rho_k)\). The result is `k.run ρk (p.run ρp)`. An external caller can apply an observer \(f:\mathrm{Val}(R)\to O\) to that result. The observer's answer type O can differ from the IR result type.

The [`interaction`](../../Sonatina/Sequent.lean) for a producer or command has environments as shapes and values of the result type as responses. A dependent specification ([`DepPoly`](../../Prelude/Container/Section.lean)) S states which environments are admissible and what the result must satisfy. Write \(c \models S\) for evidence ([`Evidence`](../../Prelude/Container/Section.lean)) of satisfaction, `Container.Evidence S c.run`.

$$
c \models S
\;:=\;
\prod_{\rho:\mathrm{Env}(\Gamma)}
\prod_{h:S.\mathrm{Pre}(\rho)}
S.\mathrm{Post}(\rho,h,\mathrm{run}(c,\rho)).
$$

The proof must work for every admission \(h\), even when the same environment has several admissions with different postconditions. At a cut, [the consumer and its split](verification.md#verifying-a-pure-cut) determine a polynomial morphism from the command interface to the producer interface. It lets the compiler [derive the producer’s contract](verification.md#what-must-a-replacement-producer-prove) from the command’s specification.

### Why substitution preserves the answer

For \(s:\mathrm{Sub}(\Gamma,\Delta)\), [`Sub.env`](../../Sonatina/Sequent.lean) interprets replacements in an environment for Δ to obtain one for Γ. Dividing the substitution ([`Sub.envDivide`](../../Sonatina/Sequent.lean)) and interpreting each part gives the same two environments as interpreting first and partitioning at the original split. Reassociation ([`Split.partitionAssoc`](../../Sonatina/Binding.lean)) preserves the inputs of all three children.

The substitution laws for producers ([`Producer.substSound`](../../Sonatina/Sequent.lean)), consumers ([`Consumer.substSound`](../../Sonatina/Sequent.lean)) and commands ([`Command.substSound`](../../Sonatina/Sequent.lean)) follow by mutual induction. For commands the equation is

$$
\mathrm{run}(d,\mathrm{env}(s,\rho))=\mathrm{run}(d[s],\rho).
$$

The tensor proof ([`tensorSound`](../../Sonatina/Sequent.lean)) applies this law to the paired operands and the identity on the remaining inputs. The unit proof ([`unitSound`](../../Sonatina/Sequent.lean)) accounts for transport across the empty support. For sums the selected cuts agree by computation. Together these establish result preservation ([`Command.reduceSound`](../../Sonatina/Sequent.lean)) for one root reduction. Every observer therefore sees the same answer. Proof transport ([`Command.reduceVerified`](../../Sonatina/Sequent.lean)) keeps the same environment and admission. The swap checks ([`Exchange.once`](../../Sonatina/Checks/Sequent.lean)) identify the exact reducts and refute a wrong order ([`Exchange.wrongOrder`](../../Sonatina/Checks/Sequent.lean)). A nested example ([`Nested.runReduced`](../../Sonatina/Checks/Sequent.lean)) exercises all three binder forms while retaining a third input.

The [verified refill rule](verification.md#refilling-a-command) reuses existing evidence for a factored command when the replacement preserves the result in every admitted environment.

## Engineering limits and proof obligations

**Cost.** Each pair and cut stores one choice per free input occurrence. Substitution traverses both arms of a case, even though execution takes only one arm. Substitution can revisit long partitions at successive nodes. The identity substitution ([`Sub.identity`](../../Sonatina/Sequent.lean)) on \(n\) occurrences constructs one left choice followed by a right choice for each remaining occurrence ([`Split.allRight`](../../Sonatina/Binding.lean)) at each step. Its explicit splits contain \(n(n+1)/2\) choices. A useful implementation test is to measure wide contexts and check whether the unchanged suffix can remain implicit.

**Effects.** The substitution theorem assumes pure, total execution. Substituting producers that publish writes into a body that uses their values in reverse order could reverse the writes. An effectful extension must justify any such change of order.

**Scope.** The formation rules enforce linear use of inputs along each execution path. Open problems for this syntax include heap separation, sharing, feedback, an interpretation in \(\mathrm{Int}(\mathrm{Poly}_\star)\) and extending the [pure cut rule](verification.md#verifying-a-pure-cut) to all formation rules.

## Sources

- A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft dissertation (2021), §4.2 pp. 72–74, §4.4 pp. 79–80 and §4.5 pp. 82–86. The co-de Bruijn encoding, two equal-typed occurrences, predicate presentation and environment splitting come from these sections.
- Schuster, Müller, Ostermann and Brachthäuser, [*Compiling Classical Sequent Calculus to Stock Hardware: The Duality of Compilation*](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf#page=6), OOPSLA 2025, extended report §2.1 Figs. 1–2 and §§2.2.1–2.2.2. The three judgments come from their sequent calculus. Their known constructor/case reduction substitutes named arguments. Sonatina uses a single result and defines simultaneous substitution for free inputs.
- C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/abs/2604.01303v1), arXiv:2604.01303v1 (2026), §5.1 Definition 5.1. The postcondition depends on the evidence admitting the input.
