# The sequent language

A command has **free inputs** and **alternative exits**. The inputs supply the values the term may use. An exit says where a result can go and what type it carries. Two inputs of the same type can supply different operands. Two exits of the same type can send the same payload to different continuations.

Consider two pure commands with inputs \([A,A]\) and one exit \([A \otimes A]\). Write κ for that exit.

```text
⟨(x,y) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(y,x) | κ⟩
⟨(y,x) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(x,y) | κ⟩
```

A caller projecting the first field receives y in the first case and x in the second. Both terms ([`Exchange.program`](../../Sonatina/Checks/Sequent.lean)) use `var` for each input. The split witness in the first pair determines which occurrence supplies each field. An optimizer removing the outer cut must preserve that routing.

## Judgments and rules

Fix a signature L of type [`Sig`](../../Sonatina/Sequent.lean). It supplies names for base types (`L.Base`), values indexed by those names (`L.ValBase`), and operation symbols indexed by their argument and reply types (`L.Op`). These three families can live in independent universes. The grammar [`Ty`](../../Sonatina/Sequent.lean) `L.Base` and interpretation [`Val`](../../Sonatina/Sequent.lean) `L` extend the signature as follows.

| Type | Lean syntax | Values |
| --- | --- | --- |
| \(a\) | `.base a` | A value of `L.ValBase a` |
| \(1\) | `.one` | The unique unit value |
| \(A \otimes B\) | `.tensor A B` | A pair containing both values |
| \(A \oplus B\) | `.sum A B` | A left value of A or a right value of B |

The [`Structural`](../../Sonatina/Sequent.lean) signature has no base types or operations. The [conditional compiler](verification.md#which-occurrence-supplies-the-load) uses its sums and tensors to represent bits and words. The [heap signature](#what-does-a-request-guarantee) has a base type for keys.

Following the [design brief](../../CHARTER.md#core-design-brief), each syntactic category is a predicate ([`Pred`](../../Sonatina/Sequent.lean)) on the input context Γ. Its inhabitants are terms. Both Γ and the exit interface Δ have type [`Ctx`](../../Sonatina/Sequent.lean) `L.Base`, a list of types. The [`Mode`](../../Sonatina/Sequent.lean) index permits requests in `.eff` and excludes them in `.pure`.

| Judgment | Meaning |
| --- | --- |
| [`Producer`](../../Sonatina/Sequent.lean) `L A Γ` | Supply a pure value of type A from Γ. |
| [`Consumer`](../../Sonatina/Sequent.lean) `L m A Δ Γ` | Accept an A, with Γ available, and continue in mode m with exits Δ. |
| [`Command`](../../Sonatina/Sequent.lean) `L m Δ Γ` | Use Γ in mode m. On return choose one occurrence in Δ and deliver a value of its type. |

Below, we omit the fixed signature argument L and write `∗` for proof-relevant separating conjunction over inputs. Its [split witness](#how-a-split-routes-occurrences) implements co-de Bruijn binding. Exits are additive. A term offers several possible destinations and a return selects one.

```text
Producer : Ty → Pred Ctx
Consumer : Mode → Ty → Ctx → Pred Ctx
Command  : Mode → Ctx → Pred Ctx

var      : Producer A [A]
lit      : L.ValBase a → Producer (.base a) []
mu       : Command .pure [A] Γ → Producer A Γ
unit     : Producer 1 []
inl      : Producer A Γ → Producer (A ⊕ B) Γ
inr      : Producer B Γ → Producer (A ⊕ B) Γ
pair     : (Producer A ∗ Producer B) Γ → Producer (A ⊗ B) Γ

covar    : Elem A Δ → Consumer m A Δ []
muTilde  : Command m Δ (A :: Γ) → Consumer m A Δ Γ
dup      : Command m Δ (A :: A :: Γ) → Consumer m A Δ Γ
drop     : Command m Δ Γ → Consumer m A Δ Γ
caseSum  : Consumer m A Δ Γ → Consumer m B Δ Γ → Consumer m (A ⊕ B) Δ Γ
split    : Command m Δ (A :: B :: Γ) → Consumer m (A ⊗ B) Δ Γ

cut      : (Producer A ∗ Consumer m A Δ) Γ → Command m Δ Γ
join     : (Command m (A :: Δ) ∗ Consumer m A Δ) Γ → Command m Δ Γ
perform  : L.Op A B → (Producer A ∗ Consumer .eff B Δ) Γ → Command .eff Δ Γ
```

The singleton support of `var` implements [Rouvoet's](#sources) `Own [A]`. A literal ([`Producer.lit`](../../Sonatina/Sequent.lean)) supplies a base value with empty support. Context extension `(Ξ ⊢ P) Γ = P (Ξ ++ Γ)` explains the input binders. The body of `muTilde` gains one input, `dup` binds the same value twice and `split` binds two fields in order. All three keep Δ fixed.

### When do two subterms use the same inputs?

- **Separate inputs.** A pair uses both producers. A cut feeds the producer's value to its consumer. A request feeds the producer's value to an operation and the reply to the consumer. Each rule partitions Γ between its two subterms.
- **Reusing a value.** [`Consumer.dup`](../../Sonatina/Sequent.lean) evaluates its body with `(x,x,ρ)`. The body can route the two occurrences to different children, each exactly once at a split. The [computed-value check](../../Sonatina/Checks/Sequent.lean) substitutes a producer, publishes one copy and returns the other ([`dupComputed`](../../Sonatina/Checks/Sequent.lean)). Duplicating a reply does not repeat its request. Duplicating a key confers no extra authority over the cell.
- **Alternative uses.** Both arms of [`Consumer.caseSum`](../../Sonatina/Sequent.lean) have the same Γ and Δ. Only the selected arm receives the retained environment and its own payload. This follows the shared context of [Schuster et al.'s Data-L rule](#sources). A conditional on \(1 \oplus 1\) can use `caseSum (drop l) (drop r)`.
- **Discarding a value.** [`Consumer.drop`](../../Sonatina/Sequent.lean) ignores the offered value of any type and continues with all of Γ. Discarding a reply still issues the request. A discarded read ([`HeapUpdate.hiddenRead`](../../Sonatina/Checks/HeapUpdate.lean)) can violate ownership even if the final answer agrees.

### How does a join bind an exit?

The rule `covar i` needs no free inputs. Its [`Elem`](../../Prelude/Indexed.lean) witness chooses an exit from Δ. A cut delivers the value to that exact occurrence ([`cutRetainsExit`](../../Sonatina/Checks/Sequent.lean)).

In `join body w k` the split w reserves inputs for k. The body gains a new head exit of type A. With an outer interface `[A,A]`, the body has three exits of the same type.

| Exit selected in `body` | Behavior of the join |
| --- | --- |
| `.here` | Run k on the payload and its reserved inputs. |
| `.there .here` | Forward the payload to the outer exit `.here`. Skip k and its reserved inputs. |
| `.there (.there .here)` | Forward the payload to the outer exit `.there .here`. Skip k and its reserved inputs. |

In general [`ExitVal.dispatch`](../../Sonatina/Sequent.lean) removes exactly one `there` when forwarding an outer exit. A join partitions the inputs once, even on a path that bypasses the handler.

The [`Join.program`](../../Sonatina/Checks/Sequent.lean) example uses `dup` on a runtime key and routes one occurrence to the body and one to the handler. Suppose the heap already contains that key. The body stores and publishes unit, then sends a payload x along one of two routes.

- On the local exit ([`Join.handles`](../../Sonatina/Checks/Sequent.lean)), the handler overwrites the cell with x and publishes a retained input y.
- On the second outer exit ([`Join.bypasses`](../../Sonatina/Checks/Sequent.lean)), the caller receives x. The cell still contains unit and the log has only the first publication.

Bypass matters for optimization. In [`PrivateWrite.Branch.overwrite`](../../Sonatina/Checks/PrivateWrite.lean) both arms of the handler overwrite the same key, so the pass can delete an earlier store. Changing just the exit skips both arms. Deleting the store would now change the observed heap ([`PrivateWrite.Branch.bypass`](../../Sonatina/Checks/PrivateWrite.lean)). The selector keeps the original for every cost function ([`PrivateWrite.Branch.earlyExit`](../../Sonatina/Checks/PrivateWrite.lean)).

The producer rule `mu` admits only a pure body with one exit. This makes its result available as a value, for instance in `Command.cut (.mu d) w k` ([`observeCut`](../../Sonatina/Checks/Universes.lean)). Use [`Command.join`](../../Sonatina/Sequent.lean) when the body can also leave through another exit or issue effects.

### Rewriting joins

Write `d ≈ e` when the [answers agree](#why-substitution-preserves-the-answer) at every input environment. In either mode this preserves the selected exit and its payload. In effectful mode it also preserves each request for every possible sequence of replies. The equations suppress input splits.

```text
join ⟨p | here⟩ k          ≈ ⟨p | k⟩
join ⟨p | there i⟩ k       ≈ ⟨p | i⟩                            (k has no free inputs)
join ⟨p | case l r⟩ k      ≈ ⟨p | case (follow l k) (follow r k)⟩
join (join d k₁) k₂        ≈ join (route d pack) (cascade k₁ k₂)
```

- [`Command.joinBeta`](../../Sonatina/Sequent.lean) feeds p directly to k using their original partition. [`Command.joinBypass`](../../Sonatina/Sequent.lean) removes a skipped handler when there are no reserved inputs to account for.
- [`Command.joinCase`](../../Sonatina/Sequent.lean) reassociates the split to make k available in both alternatives. [`Consumer.follow`](../../Sonatina/Sequent.lean) binds the head exit of each arm. Only the selected arm runs, and it can still bypass k.

The last equation ([`Command.joinAssoc`](../../Sonatina/Sequent.lean)) needs both input reassociation and exit routing. The body d has exits `A :: B :: Δ`. The first handler k₁ accepts A and may exit through `B :: Δ`. The second accepts B and has exits Δ. [`Route.pack`](../../Sonatina/Sequent.lean) combines the first two exits into one of type \(A \oplus B\). The new handler [`Consumer.cascade`](../../Sonatina/Sequent.lean) retains the inputs of both handlers.

| Exit from d | Path after reassociation |
| --- | --- |
| `.here` | Tag the A payload on the left. Run k₁, following it with k₂ on its B exit. |
| `.there .here` | Tag the B payload on the right. Discard k₁’s reserved inputs and enter k₂ directly. |
| `.there (.there i)` | Forward to i in Δ, bypassing both handlers. |

The middle path explains why nesting k₂ inside k₁ alone would lose a destination. The [`Join.reassociate`](../../Sonatina/Checks/Sequent.lean) example reserves a different key occurrence for each handler. Given an existing second key, [`Join.directJump`](../../Sonatina/Checks/Sequent.lean) allows any first key, even an absent one. Both programs write to the second key and publish once. Accidentally executing k₁ could trap or add a publication.

The [direct-jump check](../../Sonatina/Checks/Sequent.lean) applies the general law to interleaved input occurrences ([`Join.reassociate`](../../Sonatina/Checks/Sequent.lean)). The unused key can be absent from the heap because the first handler is skipped ([`Join.directJump`](../../Sonatina/Checks/Sequent.lean)).

A [`Route`](../../Sonatina/Sequent.lean) assigns each exit occurrence a new destination and a pure producer adapting the payload. [`Command.route`](../../Sonatina/Sequent.lean) and [`Consumer.route`](../../Sonatina/Sequent.lean) propagate that assignment to covariables, keeping locally bound exits fixed under a join ([`Route.lift`](../../Sonatina/Sequent.lean)). Routing the syntax and then evaluating agrees with evaluating and then routing the result ([`Command.evalRoute`](../../Sonatina/Sequent.lean), [`Consumer.evalRoute`](../../Sonatina/Sequent.lean)).

## How a split routes occurrences

A [`Split`](../../Sonatina/Binding.lean) witness partitions Γ into two subsequences, preserving the order within each. For the disjoint list algebra ([`Split.disjoint`](../../Sonatina/Binding.lean)), separating conjunction ([`PRSA.Star`](../../Prelude/Separation.lean)) expands to

$$
(P \ast Q)(\Gamma) =
\sum_{\Gamma_1,\Gamma_2}\;
\sum_{w:\mathrm{Split}(\Gamma_1,\Gamma_2,\Gamma)}
P(\Gamma_1)\times Q(\Gamma_2).
$$

This is the polynomial structure of a formation rule. At fixed Γ each choice of subcontexts and witness gives a shape with two positions, one for a P term and one for a Q term. Lean's recursive constructors store the left term, witness and right term separately because the nested occurrence in `Star` involves locally bound type indices. [`Sequent.pair`](../../Sonatina/Sequent.lean) and [`Sequent.cut`](../../Sonatina/Sequent.lean) take the conjunction directly and unpack it.

For example, `Command.cut .var (.left .nil) (.covar .here)` has judgment `Command .pure [A] [A]`. The split assigns the sole input to the producer. The covariable selects the exit through its own occurrence witness. The exit never participates in the input split.

In the opening example ([`Exchange.program`](../../Sonatina/Checks/Sequent.lean)), the complete judgment is `Command .pure [A ⊗ A] [A,A]`. The outer cut sends both inputs to the producer. Inside that producer both splits into singletons are available.

| Witness at the pair | First occurrence x | Second occurrence y | Pair delivered |
| --- | --- | --- | --- |
| `left (right nil)` | left field | right field | (x,y) |
| `right (left nil)` | right field | left field | (y,x) |

The `split` consumer binds the fields in the order delivered. Its body pairs them in reverse order, so the second command's two swaps cancel. The [conditional compiler](verification.md#which-occurrence-supplies-the-load) interprets these same witnesses over calldata offsets to select a runtime operand.

## Substitution and cut reduction

A simultaneous substitution `Sub Γ Θ` supplies one pure producer for each input of Γ. The producers together use exactly Θ. Its definition ([`Sequent.Sub`](../../Sonatina/Sequent.lean)) uses iterated separating conjunction ([`Stars`](../../Sonatina/Resources/IteratedSeparation.lean)).

```text
Sub Γ Θ = Stars Producer Γ Θ

Command.subst : Command m Δ Γ → Sub Γ Θ → Command m Δ Θ
```

At an empty list `Stars` lifts the unit witness `Emp` to the universe of the conjunction. At a nonempty list `Sub (A :: Γ)` unfolds to `Producer A ∗ Sub Γ`.

Substitution preserves the mode and exit interface. [`Producer.subst`](../../Sonatina/Sequent.lean) replaces `var` with its assigned producer and leaves `lit` unchanged. [`Consumer.subst`](../../Sonatina/Sequent.lean) preserves the selected exit of `covar` and passes the same substitution to both case arms. [`Sub.lift`](../../Sonatina/Sequent.lean) maps fresh inputs to themselves once under `muTilde` and twice under `dup` or `split`. At each pair, cut, join or request, [`Sub.divide`](../../Sonatina/Sequent.lean) follows the node's witness and regroups the replacements into two substitutions and a split of Θ. A join binds an exit, so its body needs no extra input replacement.

[`Command.reduce`](../../Sonatina/Sequent.lean) contracts one principal cut at the root of a **pure, single-exit command**. A join or any other unmatched root stays intact.

```text
⟨unit    | drop d⟩         ↦   d
⟨inl p   | caseSum l r⟩    ↦   ⟨p | l⟩
⟨inr q   | caseSum l r⟩    ↦   ⟨q | r⟩
⟨(p,q)   | split (u,v). c⟩ ↦   c[p/u, q/v]
```

Unit has empty support, so all inputs reach d ([`Split.partitionEmptyLeft`](../../Sonatina/Binding.lean)). Each sum step ([`selectArms`](../../Sonatina/Checks/Sequent.lean)) keeps the split and connects the payload to the selected arm. The tensor step combines the two producers with an identity substitution for c's remaining inputs. Reassociation changes `(p ∗ q) ∗ id` into `p ∗ (q ∗ id)`, the order required by the body. [`Split.assocPreserves`](../../Sonatina/Binding.lean) preserves the injections of all three constituent contexts, including repeated types.

## Execution and verification

An environment ([`Env`](../../Sonatina/Sequent.lean)) supplies one value per input in order. [`Producer.run`](../../Sonatina/Sequent.lean), [`Consumer.eval`](../../Sonatina/Sequent.lean) and [`Command.eval`](../../Sonatina/Sequent.lean) give the judgments these meanings.

```text
Producer A Γ      → Env Γ → Val A
Consumer m A Δ Γ  → Env Γ → Val A → Answer m Δ
Command m Δ Γ     → Env Γ → Answer m Δ

Answer .pure Δ = ExitVal Δ
Answer .eff  Δ = Free Eff (ExitVal Δ)
```

An [`ExitVal`](../../Sonatina/Sequent.lean) carries an exit occurrence and a value of the type at that occurrence. [`Answer`](../../Sonatina/Sequent.lean) gives an effectful computation a well-founded tree of requests with an exit at each return. At a cut, [`Split.partition`](../../Sonatina/Binding.lean) divides the environment into \((\rho_p,\rho_k)\). The result is `k.eval ρk (p.run ρp)`. At a join, [`resume`](../../Sonatina/Sequent.lean) dispatches a pure exit immediately. In effectful mode it uses [`Free.bind`](../../Prelude/Container/Free.lean) to dispatch at each return of the body.

### What does a request guarantee?

[`Command.perform`](../../Sonatina/Sequent.lean) forms a [`Request`](../../Sonatina/Sequent.lean) from an operation `op : L.Op A B` and the argument produced at type A. In the container [`Eff`](../../Sonatina/Sequent.lean) `L`, such a request has a continuation for each reply in `Val L B`. The signature specifies what a reply must contain. Each implementation determines which replies can occur.

In [`HeapSig`](../../Sonatina/Sequent/Heap.lean), a [`Key`](../../Sonatina/Sequent/Heap.lean) denotes a natural number. A load or store can take its key from a literal ([`Producer.key`](../../Sonatina/Sequent/Heap.lean)), a free input or a bound value. The heap implementation stores a type and value together as a [`Cell`](../../Sonatina/Sequent/Heap.lean).

| [`HeapOp`](../../Sonatina/Sequent/Heap.lean) | Argument | Reply on success |
| --- | --- | --- |
| `load A` | Key | \(A \oplus 1\). A matching cell gives its value on the left. A different stored type gives unit on the right ([`Cell.read`](../../Sonatina/Sequent/Heap.lean)). |
| `store` | \(\mathrm{Key}\otimes A\) | Unit after replacing the owned cell with the typed value. |
| `publish` | \(A\) | Unit after recording the typed value in the publication log. |

This command loads from its only input and forwards the entire reply to its only exit.

```lean
example (A : Ty HeapSig.Base) : Command HeapSig .eff [.sum A .one] [Key] :=
  .perform (HeapOp.load A) .var (.left .nil) (.covar .here)
```

[`Command.lower`](../../Sonatina/Sequent/Heap.lean) uses [`lowerRequests`](../../Sonatina/Sequent/Heap.lean) to translate requests into heap operations and collect publications in order on successful return. The [`Heap.machine`](../../Sonatina/Resources/HeapMachine.lean) traps on an absent key. Such a trap carries only unit. No heap or publication prefix is available on that exit. The input split establishes occurrence routing. Access to an owned key requires a [separate argument](verification.md#private-writes).

### What does a pure caller verify?

For `.pure [R]`, [`Consumer.run`](../../Sonatina/Sequent.lean) and [`Command.run`](../../Sonatina/Sequent.lean) extract the sole exit's payload. An external caller can observe it through \(f:\mathrm{Val}(R)\to O\). The [`interaction`](../../Sonatina/Sequent.lean) for a producer or pure single-exit command has environments as shapes and result values as responses. Following [Aberlé](#sources), a dependent specification ([`DepPoly`](../../Prelude/Container/Section.lean)) S states which environments are admissible and what the result must satisfy. Write \(c \models S\) for [`Evidence`](../../Prelude/Container/Section.lean) of satisfaction, `Container.Evidence S c.run`.

$$
c \models S
\;:=\;
\prod_{\rho:\mathrm{Env}(\Gamma)}
\prod_{h:S.\mathrm{Pre}(\rho)}
S.\mathrm{Post}(\rho,h,\mathrm{run}(c,\rho)).
$$

The proof must work for every admission \(h\), even when one environment has several admissions with different postconditions. At a pure cut [the consumer and its split](verification.md#verifying-a-pure-cut) determine a polynomial morphism from the command interface to the producer interface. It lets the compiler [derive the producer’s contract](verification.md#what-must-a-replacement-producer-prove) from the command’s specification.

### Why substitution preserves the answer

For \(s:\mathrm{Sub}(\Gamma,\Theta)\), [`Sub.env`](../../Sonatina/Sequent.lean) interprets replacements in an environment for Θ to obtain one for Γ. Dividing the substitution ([`Sub.envDivide`](../../Sonatina/Sequent.lean)) and interpreting each part gives the same two environments as interpreting first and partitioning at the original split.

The substitution laws for [`Producer.substSound`](../../Sonatina/Sequent.lean), [`Consumer.evalSubst`](../../Sonatina/Sequent.lean) and [`Command.evalSubst`](../../Sonatina/Sequent.lean) follow by mutual induction. For commands the equation uses [`Agree`](../../Sonatina/Sequent.lean).

$$
\mathrm{Agree}_m(\mathrm{eval}(d,\mathrm{env}(s,\rho)),\ \mathrm{eval}(d[s],\rho)).
$$

In pure mode this is equality of the exit occurrence and payload. In effectful mode [`Free.Agreement`](../../Prelude/Container/Free.lean) requires the same request and recursively agreeing continuations at **every** possible reply, with equal results at leaves. Producers remain pure throughout substitution. An optimization that removes an effect, such as a [private write](verification.md#private-writes), needs its own observational argument.

The singleton result laws ([`Consumer.substSound`](../../Sonatina/Sequent.lean), [`Command.substSound`](../../Sonatina/Sequent.lean)) give ordinary equality of `run` results. The tensor proof ([`tensorSound`](../../Sonatina/Sequent.lean)) uses this equality after rearranging the environment ([`Split.partitionAssoc`](../../Sonatina/Binding.lean)). Together with unit transport and the sum cases, this gives [`Command.reduceSound`](../../Sonatina/Sequent.lean). Lean checks both input orders ([`Exchange.once`](../../Sonatina/Checks/Sequent.lean), [`Exchange.twice`](../../Sonatina/Checks/Sequent.lean)) and rejects a wrong one ([`Exchange.wrongOrder`](../../Sonatina/Checks/Sequent.lean)). [`Command.reduceVerified`](../../Sonatina/Sequent.lean) and the [verified refill rule](verification.md#refilling-a-command) preserve the original postcondition evidence at each admission.

## Engineering limits and proof obligations

Each pair, cut, join and request stores one routing choice per free input occurrence. Substitution visits both arms of a case and can revisit long partitions at successive nodes. The identity substitution ([`Sub.identity`](../../Sonatina/Sequent.lean)) on \(n\) inputs constructs one left choice followed by a right choice ([`Split.allRight`](../../Sonatina/Binding.lean)) for every remaining input at each step. Its explicit splits contain \(n(n+1)/2\) choices. The cost of substituting under binders in wide contexts remains an [implementation question](../../ROADMAP.md#1-compose-verified-ir-terms).

The [measured exchange pass](verification.md#cost-of-the-exchange-pass) needs no simultaneous substitution. At depths 8, 64 and 512, search allocated 14, 70 and 518 small objects per hit respectively. Reconstruction shared the skipped arm even when it grew from one to 1,024 wrappers. These measurements concern this path through pure syntax.

Open questions include an interpretation in \(\mathrm{Int}(\mathrm{Poly}_\star)\), feedback and extending the [pure cut rule](verification.md#verifying-a-pure-cut) to general exit interfaces and effects.

## Sources

- A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft dissertation (2021), §4.2 pp. 72–74, §4.4 pp. 79–80 and §4.5 pp. 82–86 on co-de Bruijn syntax, predicates and environment splitting. §§4.8–4.9, pp. 95–99 develop command trees with dependent responses.
- Schuster, Müller, Ostermann and Brachthäuser, [*Compiling Classical Sequent Calculus to Stock Hardware: The Duality of Compilation*](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf#page=6), OOPSLA 2025, extended report §2.1 Figs. 1–2 and §§2.2.1–2.2.2. Sonatina adapts the three judgments, shared case context and principal cut reductions. Separating free inputs from additive exits and restricting `mu` to pure single-exit bodies are Sonatina design choices.
- C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/abs/2604.01303v1), arXiv:2604.01303v1 (2026), §5.1 Definition 5.1. The postcondition depends on the evidence admitting the input.
