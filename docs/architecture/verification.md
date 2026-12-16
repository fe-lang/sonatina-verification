# What justifies changing a sequent?

A [well-typed term](sequents.md#judgments-and-rules) accounts for every free occurrence. Two such terms can still return different answers. The proof required for a replacement depends on what the caller observes.

## Verifying a pure cut

A cut connects `Producer A Γ` and `Consumer A (R :: Δ)` to form `Command (R :: Θ)`. Its witness `w : Split Γ Δ Θ` partitions each input environment \(\rho\) into the producer's inputs \(u\) and the inputs \(v\) retained by the consumer \(k\). Write \(I(A,\Gamma)\) for the [interface](sequents.md#execution-and-verification) with input \(\mathrm{Env}(\Gamma)\) and response \(\mathrm{Val}(A)\). The [consumer and split](../../Sonatina/Sequent.lean#L401) determine a [polynomial morphism](../../Prelude/Container/Core.lean#L99)

$$
L:I(R,\Theta)\longrightarrow I(A,\Gamma),
\qquad
L.\mathrm{shape}(\rho)=u,\quad
L.\mathrm{position}(\rho,x)=\mathrm{run}(k,v,x).
$$

The caller sends \(u\) to the producer. On the way back the consumer turns its answer \(x\) into the result of the command. [Running the morphism](../../Sonatina/Sequent.lean#L406) with the producer as provider gives the same function as interpreting the cut. The interpreter partitions the environment once.

Suppose \(P\) specifies the producer and \(S\) specifies the command. The [consumer premise](../../Sonatina/Sequent.lean#L410) is [`L.Lift S P`](../../Prelude/Container/Action.lean#L29). For every input \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), it asks for an [action](../../Prelude/Container/Action.lean#L24) of type

$$
\sum_{a:P.\mathrm{Pre}(u)}
\prod_{x:\mathrm{Val}(A)}
\bigl(P.\mathrm{Post}(u,a,x)\to
S.\mathrm{Post}(\rho,h,\mathrm{run}(k,v,x))\bigr).
$$

This is the [dependent polynomial action](../../Prelude/Container/Section.lean#L83) of \(P\) at \(u\), with the caller's goal substituted at each possible answer. [`cutAction`](../../Sonatina/Checks/Universes.lean#L164) checks this by definitional equality. The producer admission \(a\) must be chosen before the producer answers. The decoder can depend on the answer and on the evidence for that answer.

[`Producer.verifyCut`](../../Sonatina/Sequent.lean#L418) is a [dependent separating implication](../../Prelude/Separation.lean#L144). Fixing the producer \(p\) leaves an obligation for each compatible split \(w\) and consumer \(k\). The [formation rule](../../Sonatina/Sequent.lean#L65) and the [uncurried proof](../../Sonatina/Checks/Universes.lean#L123) use the same triple \(\langle p,w,k\rangle\). [`Action.eval`](../../Prelude/Container/Action.lean#L56) applies the decoder to the actual response and its proof under the chosen admission. The split accounts for syntactic occurrences. Ownership of runtime memory needs a separate argument.

This rule combines [Rouvoet’s quantification over compatible extensions](sequents.md#sources) (§4.4, p. 79) with the one-call case of C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1 (2026), §§5.1–5.2, Definitions 5.1–5.2. A lift [verifies the one-call implementation](../../Prelude/Container/Verified.lean#L254) and its [action can be recovered](../../Prelude/Container/Verified.lean#L259). The interpreter needs no intermediate call tree.

The [nested example](../../Sonatina/Checks/Sequent.lean#L121) sends \((x,y)\) to a consumer that retains \(z\) and returns \((y,z,x)\). For arbitrary inputs, [two admissions](../../Sonatina/Checks/Sequent.lean#L130) check the first and last fields [after reduction](../../Sonatina/Checks/Sequent.lean#L166). The [ordered contract](../../Sonatina/Checks/Sequent.lean#L136) suffices. The producer also satisfies a [weaker contract](../../Sonatina/Checks/Sequent.lean#L155) allowing either order. When x is a left tag and y is a right tag, that contract permits the consumer to return a left tag in the first field. The first admission requires a right tag.

### What must a replacement producer prove?

Fix \(k,w,S\) and leave the producer open. [`Hom.demand`](../../Prelude/Container/Action.lean#L187) computes a contract \(D\) at the producer’s own interface. At input \(u\), its admissions record every admitted caller that sends \(u\).

$$
\begin{aligned}
D.\mathrm{Pre}(u)
  &= \sum_{\rho:\mathrm{Env}(\Theta)}
     S.\mathrm{Pre}(\rho)\times(L.\mathrm{shape}(\rho)=u),\\
D.\mathrm{Post}(u,(\rho,h,e),x)
  &= S.\mathrm{Post}(\rho,h,L.\mathrm{position}(\rho,x)).
\end{aligned}
$$

The producer still runs on \(u\) alone. Its proof must work for every such \((\rho,h,e)\), including callers retaining different values. For a general polynomial where the response type depends on the input, the definition transports \(x\) along \(e^{-1}\) before decoding it.

| Question | Checked relationship |
| --- | --- |
| Does a particular producer \(p\) suffice? | [Extract](../../Prelude/Container/Action.lean#L192) evidence of \(p\models D\) from a verified cut or [verify the cut](../../Prelude/Container/Action.lean#L196) from that evidence. The round trips preserve the [caller proof](../../Prelude/Container/Action.lean#L199) and [each provider witness](../../Prelude/Container/Action.lean#L202). |
| Can we use a supplied contract \(P\)? | A lift gives a [specification map](../../Prelude/Container/Action.lean#L210) from \(D\) to \(P\). [Conversely](../../Prelude/Container/Action.lean#L215), the map supplies the lift. [`Evidence.map`](../../Prelude/Container/Section.lean#L210) then takes evidence for \(P\) back to evidence for \(D\). |
| What happens under two calls? | For composable morphisms, deriving demand directly or in stages gives [maps in both directions](../../Prelude/Container/Action.lean#L219) and the [same witness at the caller](../../PreludeTests/Container.lean#L342). |

Lean checks that the specification map, the one-call implementation and the separating rule yield [the same cut evidence](../../Sonatina/Checks/Universes.lean#L151). Exactness here concerns satisfaction of \(S\). To justify a rewrite, \(S\) must require the observations that the replacement is obliged to preserve. A permissive specification can admit distinguishable results.

### Deriving obligations from a consumer

Fix the inputs \(v\) retained by a consumer \(k\). Let \(Q(x,r)\) describe what the caller requires of result \(r\) when the producer offers \(x\). For example, to eliminate a branch, require the observed result to agree with that of the proposed constant for every flag.

[`Consumer.Obligation`](../../Sonatina/Analysis/Consumer.lean#L23) computes a type of evidence from \(k,v,Q\) by inspecting the consumer. Write \(d[v]\) for running a command in environment \(v\).

| Consumer | Evidence required |
| --- | --- |
| `covar` | For each \(x\), prove \(Q(x,x)\). |
| `muTilde d` | For each \(x\), prove \(Q(x,d[x::v])\). |
| `dropUnit d` | Prove \(Q((),d[v])\) once. |
| `caseSum l r` | Give both proofs at \(v\). Use \(Q(\mathrm{inl}(x),z)\) for the left payload \(x\) and \(Q(\mathrm{inr}(y),z)\) for the right payload \(y\), where \(z\) is the arm's result. |
| `split d` | For each \(x,y\), prove \(Q((x,y),d[x::y::v])\). |

[`atInput`](../../Sonatina/Analysis/Consumer.lean#L35) takes this evidence and an offered \(x\) to a proof of \(Q(x,\mathrm{run}(k,v,x))\). [`ofInputs`](../../Sonatina/Analysis/Consumer.lean#L49) takes a proof for every input back to the generated obligations. Starting from a pointwise proof and selecting an input after this translation [recovers the same witness](../../Sonatina/Analysis/Consumer.lean#L63) at that input. The relation can carry data.

For a cut, [`Requirements`](../../Sonatina/Analysis/Consumer.lean#L82) partitions the environment with the term's split. For each \(\rho,h\) it asks for one producer admission \(a\) and generates the obligations at \(v\) with

$$
Q(x,r) = P.\mathrm{Post}(u,a,x) \to S.\mathrm{Post}(\rho,h,r).
$$

[`toAccepts`](../../Sonatina/Analysis/Consumer.lean#L87) turns this evidence into the semantic cut premise. [`ofAccepts`](../../Sonatina/Analysis/Consumer.lean#L93) goes back. Both preserve the choice of \(a\). Lean checks [recovery of the postcondition witness](../../Sonatina/Checks/Universes.lean#L134) at the actual producer result, with independent universes for the two contracts' admissions and postconditions.

The scope of \(a\) matters. Suppose one admission guarantees a zero payload on the left and the other guarantees it on the right. [Neither admission covers both arms](../../Sonatina/Checks/Consumer.lean#L44), so `Requirements` fails for that contract. Yet [every pure supplier satisfying it](../../Sonatina/Checks/Consumer.lean#L122) yields zero after the consumer discards the tag. Both postconditions hold at the same answer. [Regrouping producer evidence](../../Sonatina/Checks/Consumer.lean#L101) lets [the same cut](../../Sonatina/Checks/Consumer.lean#L109) use both. This relies on a single pure answer. The [counterexample for permissions](../notes/prototype-audit.md#two-admissions-for-one-pure-result) shows why this conversion cannot authorize an effectful request. In general [different caller admissions can require different choices](../../Sonatina/Checks/Consumer.lean#L50). The generated obligations characterize the given cut premise. Refuting that premise alone provides no distinguishing execution.

For small offered types, [`decideFinite`](../../Sonatina/Analysis/Consumer.lean#L118) takes a decision procedure for each \(Q(x,r)\) and returns evidence or a refutation of the generated obligation. It holds \(v\) fixed and stops at the first failed arm. Enumerating all combinations of offered fields and retaining their witnesses can cost exponential time and space.

In the checks, a [nested case](../../Sonatina/Checks/Consumer.lean#L68) swaps a pair on the last of three routes. The check [rejects first projection](../../Sonatina/Checks/Consumer.lean#L76) and [accepts testing field equality](../../Sonatina/Checks/Consumer.lean#L83). The symbolic rules require no enumeration. Both methods use the interpreter at command bodies. The exact demand can retain the whole consumer. Simplifying that contract, finding admissions automatically and deriving conditions inside command bodies remain open.

### What does a case require of both arms?

The [conditional exchange](../../Sonatina/Checks/Hole.lean#L92) takes a flag and two fields. Its [two results](../../Sonatina/Checks/Hole.lean#L95) are \((x,y)\) on the left and \((y,x)\) on the right. Consider replacing the second arm so both return \((x,y)\). Both commands still consume the flag.

A caller that [adds the field labels](../../Sonatina/Checks/Hole.lean#L100) accepts the replacement. [First projection](../../Sonatina/Checks/Hole.lean#L106) can distinguish it. For that observer the [desired postcondition](../../Sonatina/Checks/Hole.lean#L110) says that the first field equals \(x\).

Let \(P\) be the contract on the flag producer, with input environment \(u\). Write \(L_a\) and \(R_a\) for its postconditions on the left and right tags under admission \(a\). At each admitted joint input, the [case and unit rules](#deriving-obligations-from-a-consumer) on [this consumer](../../Sonatina/Checks/Hole.lean#L86) give

$$
\sum_{a:P.\mathrm{Pre}(u)}
  (L_a \to x = x) \times (R_a \to y = x).
$$

Reflexivity supplies the left proof. Symmetry puts the right equality in input order. This yields the [exact requirement](../../Sonatina/Checks/Hole.lean#L121)

$$
\sum_{a:P.\mathrm{Pre}(u)}
\bigl(P.\mathrm{Post}(u,a,\mathrm{inr}(())) \to x = y\bigr).
$$

One admission \(a\) must cover both arms. This is [sufficient](../../Sonatina/Checks/Hole.lean#L125) because the left arm already returns \(x\) first. It is [necessary](../../Sonatina/Checks/Hole.lean#L132) because the handler must also accept the right tag whenever allowed by that same admission. Separately, the producer must meet \(P\) for the cut rule to apply.

For a particular flag producer \(p\), the [exact condition](../../Sonatina/Checks/Hole.lean#L149) simplifies further. At every admitted input, if \(p\) returns the right tag, the retained fields must agree. Lean checks [sufficiency](../../Sonatina/Checks/Hole.lean#L152) using the [graph of the producer](../../Prelude/Container/Section.lean#L152) and [necessity](../../Sonatina/Checks/Hole.lean#L158) by evaluating the demand. When the [producer forwards its input](../../Sonatina/Checks/Hole.lean#L166), only right inputs require equality.

If the caller can retain any two tags, the same flag can arrive with unequal fields. Hence the producer [must always choose left](../../Sonatina/Checks/Hole.lean#L190). A [producer that consumes the flag and returns left](../../Sonatina/Checks/Hole.lean#L180) meets the unrestricted demand. This preserves first projection. Eliminating the flag input itself is a different transformation.

## Refilling a command

Fix a command \(d:\mathrm{Command}\,(R :: \Gamma)\) and a [dependent specification](sequents.md#execution-and-verification) \(S\) on its environments and results. [`Command.refill`](../../Sonatina/Sequent.lean#L204) requires four pieces of data.

1. A [factorization](../../Sonatina/Core/Hole.lean#L23) with a context \(K:X\to\mathrm{Command}\,(R :: \Gamma)\), an original filler \(x_0:X\) and evidence \(K(x_0)=d\).
2. A proposed filler \(x:X\).
3. For every environment \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), evidence that running \(K(x_0)\) and \(K(x)\) in \(\rho\) gives equal results of type R.
4. Evidence of \(d \models S\).

The rule [pulls the tests back through the context](../../ARCHITECTURE.md#pulling-observations-back-through-a-context). It uses reconstruction and result equality to transport the original postcondition at the same \(\rho\) and \(h\). The result is evidence of \(K(x) \models S\).

In the [tensor example](../../Sonatina/Checks/Hole.lean#L27) the pass supplies the hole at the body of `split`. For the replacement that exchanges the fields, take \(Q(p,r)\) to mean \(f(p)=f(r)\). The generated obligation reduces to \(f(x,y)=f(y,x)\) for all \(x,y\). This is [sufficient](../../Sonatina/Checks/Hole.lean#L39) and [necessary](../../Sonatina/Checks/Hole.lean#L46) for this factorization with all inputs admitted. A [sum of labels](../../Sonatina/Checks/Hole.lean#L65) passes even for unequal fields. That agreement licenses a candidate for this observer. Transporting arbitrary postconditions requires equality of the whole pair, as in [`equalInputs`](../../Sonatina/Checks/Hole.lean#L77).

## Conditional return example

For `if word0 then return 263 else return 7`, the [source](../../SonatinaExamples/Branch/Source.lean#L22) observes the selected literal modulo 256. The [compiler client](../../SonatinaExamples/Branch/Source.lean#L54) holds the natural numbers outside the IR. Its command takes a flag of type \(1 \oplus 1\) and returns a reference of that type. The [tests](../../SonatinaExamples/Branch/Source.lean#L73) compare the low bytes of the resulting literals for both flag values.

1. [`initial`](../../SonatinaExamples/Branch/Source.lean#L60) constructs a [case on the flag](../../SonatinaExamples/Branch/Source.lean#L45). The zero arm returns a left reference and the nonzero arm returns a right reference. The [caller](../../SonatinaExamples/Branch/Source.lean#L35) looks up the reference in the literal table. Lean checks [routing for arbitrary closed arms](../../SonatinaExamples/Checks/Source.lean#L32) and [full values before observation](../../SonatinaExamples/Checks/Source.lean#L17). With literals 0 and 1, [reversing the arms](../../SonatinaExamples/Checks/Source.lean#L27) breaks the source contract at zero input.
2. [`decideFold`](../../SonatinaExamples/Branch/Source.lean#L84) asks whether every route through the [consumer](../../SonatinaExamples/Branch/Source.lean#L40) agrees with the zero arm under a supplied observer. It uses [`decideFinite`](#deriving-obligations-from-a-consumer) on the flag. For 7 and 263, [the byte observer permits the fold and full lookup rejects it](../../SonatinaExamples/Checks/Source.lean#L38). For 7 and 42, [distinct references prevent folding](../../SonatinaExamples/Checks/Source.lean#L43) and [two references to the same entry permit it](../../SonatinaExamples/Checks/Source.lean#L46).
3. [`alternatives`](../../SonatinaExamples/Branch/Source.lean#L94) uses this decision on the initial source program with the byte observer. On success, [`fold`](../../SonatinaExamples/Branch/Source.lean#L77) changes the command context from `[bit, bit]` to `[.one]`, eliminating the flag input. The [closed command](../../SonatinaExamples/Branch/Source.lean#L51) returns unit and the caller supplies the zero-input literal. The [candidate](../../Sonatina/Core/Choice.lean#L22) carries proof of agreement on the observable byte.
4. [`select`](../../SonatinaExamples/Branch/Source.lean#L99) compares the initial program and any folded candidate under the [backend cost](../../SonatinaExamples/Branch.lean#L49). [`emit`](../../SonatinaExamples/Branch.lean#L42) uses [the absence of a dynamic input](../../SonatinaExamples/Branch.lean#L25) to establish input independence and emit a straight-line return. Otherwise it evaluates the term at both flags. The [backend](../../SonatinaExamples/Branch.lean#L36) chooses whether to share or duplicate the return instructions.

[`BranchCompiler.correct`](../../SonatinaExamples/Branch.lean#L94) covers both objectives, arbitrary calldata and storage, and an initially empty stack and memory at PC zero. With fuel 16, the local opcode machine returns one word, preserves storage and reports the stated path gas bound. [Byte checks](../../SonatinaExamples/Checks/Branch.lean#L40) cover all three layouts. The theorem starts with a parsed expression and ends at opcode execution. Parsing, arbitrary runtime operands and execution of encoded bytes by EVMLean remain outside its scope.

[`runCandidate`](../../SonatinaExamples/Branch.lean#L84) composes three facts at the flag supplied by calldata. The [input certificate](../../SonatinaExamples/Branch/Source.lean#L70) relates the source to the initial program. The [rewrite witness](../../Sonatina/Core/Choice.lean#L24) relates that program to the chosen term. The [emission theorem](../../SonatinaExamples/Branch.lean#L70) relates the chosen term to machine execution. The [constant-return test](../notes/prototype-audit.md#what-does-the-branch-compiler-test) distinguishes an invalid rewrite from a backend error.

## Supporting results on runs and resources

The [dependent rule for a hole](../../ARCHITECTURE.md#dependent-separation-at-the-hole) also needs an account of what a continuation retains across a call.

- For [one returning call](../notes/resource-polynomials.md), the same dependent action used by a pure cut describes a command with a continuation when applied to an interface that carries both resource splits. Applying it again to a contract gives the evidence required by that continuation. [Extending a local adapter](../notes/resource-lenses.md#verify-locally) uses the actual return split in both the term and its proof.
- For [a well-founded sequence of calls](../notes/resource-polynomials.md#sequencing-returning-calls), each reply determines the next resource index. The next admission can depend on the evidence returned by the preceding call. Carrying a separate frame through the sequence requires a [local contract or additional proof](../notes/resource-polynomials.md#what-the-continuation-can-retain).
- [Verified implementation substitution](../notes/resource-lenses.md#substituting-a-verified-implementation) replaces each abstract call by a well-founded computation. The caller’s proof applies at the actual resumption split. The contract must specify any intermediate observations the caller needs to preserve.
- [Deriving the requirement on an implementation](../notes/resource-lenses.md#what-does-a-caller-require-of-a-lowering) is exact for a fixed continuation. When one implementation supplies several calls, the enclosing proof can constrain their replies jointly.
- [`Lift.verify`](../../Sonatina/Checks/Reassociation.lean#L38) transfers partial correctness given a run isomorphism, a map back to source admissions and a map forward on postconditions over corresponding runs. It assumes those maps and does not establish termination.
- [`Rule`](../../Sonatina/Checks/Reassociation.lean#L62) states the obligation for verification under reassociation of three resource fragments. [`Frame.checked`](../../Sonatina/Checks/Reassociation.lean#L110) preserves a particular third heap fragment containing the sum of two values. A rule connecting the effectful execution of a sequent to that resource calculation remains open.
