# What justifies changing a sequent?

A [well-typed term](sequents.md#judgments-and-rules) accounts for every free occurrence. Two such terms can still return different answers. The proof required for a replacement depends on what the caller observes.

## Verifying a pure cut

Fix a producer \(p\), a consumer \(k\) and the split \(w\) in their cut. A [producer contract](../../Sonatina/Sequent.lean#L183) \(P\) describes the returned value on the producer's own inputs. The command contract \(S\) describes the final answer. For each joint environment \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), let \((\rho_p,\rho_k)=w.\mathrm{partition}(\rho)\). The [consumer obligation](../../Sonatina/Sequent.lean#L385) is

$$
\sum_{a:P.\mathrm{Pre}(\rho_p)}
\prod_{x:\mathrm{Val}(A)}
\bigl(P.\mathrm{Post}(\rho_p,a,x)\to
S.\mathrm{Post}(\rho,h,\mathrm{run}(k,\rho_k,x))\bigr).
$$

The proof chooses an admission for the producer and must handle every value that its contract allows. The proof can inspect the joint environment. Execution of the consumer receives only its part and the value. [`Producer.verifyCut`](../../Sonatina/Sequent.lean#L395) is a [dependent separating implication](../../Prelude/Separation.lean#L243) at the producer. It quantifies over compatible consumers and splits. The interpreter passes the producer's result directly to the consumer. Applying the obligation to this result and its proof supplies exactly the postcondition of the cut.

This is Sonatina's rule for the pure interpreter. It combines Rouvoet's quantification over compatible extensions (dissertation §4.4, p. 79) with Aberlé's admission-dependent postconditions and continuation premise (§§5.1–5.2). See the [sources](sequents.md#sources). The split tracks syntactic occurrences. Ownership of runtime memory needs a separate argument.

The [nested example](../../Sonatina/Checks/Sequent.lean#L121) sends \((x,y)\) to a consumer that retains \(z\) and returns \((y,z,x)\). For arbitrary inputs, [two admissions](../../Sonatina/Checks/Sequent.lean#L130) check the first and last fields [after reduction](../../Sonatina/Checks/Sequent.lean#L166). The [ordered contract](../../Sonatina/Checks/Sequent.lean#L136) suffices. The producer also satisfies a [weaker contract](../../Sonatina/Checks/Sequent.lean#L155) allowing either order. When x is a left tag and y is a right tag, that contract permits the consumer to return a left tag in the first field. The first admission requires a right tag. Inferring a sufficient contract from an arbitrary consumer remains open.

### What does a case require of both arms?

The [conditional exchange](../../Sonatina/Checks/Hole.lean#L79) takes a flag and two fields. Its [two results](../../Sonatina/Checks/Hole.lean#L82) are \((x,y)\) on the left and \((y,x)\) on the right. Consider replacing the second arm so both return \((x,y)\). Both commands still consume the flag.

A caller that [adds the field labels](../../Sonatina/Checks/Hole.lean#L87) accepts the replacement. [First projection](../../Sonatina/Checks/Hole.lean#L93) can distinguish it. For that observer the [desired postcondition](../../Sonatina/Checks/Hole.lean#L97) says that the first field equals x.

Let P be a contract on the flag producer, with input environment u. At each admitted joint input, the [exact requirement](../../Sonatina/Checks/Hole.lean#L108) for the consumer obligation is

$$
\sum_{a:P.\mathrm{Pre}(u)}
\bigl(P.\mathrm{Post}(u,a,\mathrm{inr}(())) \to x = y\bigr).
$$

One admission a must cover both arms. This is [sufficient](../../Sonatina/Checks/Hole.lean#L112) because the left arm already returns x first. It is [necessary](../../Sonatina/Checks/Hole.lean#L120) because the handler must also accept the right tag whenever allowed by that same admission. Separately, the producer must meet P for the cut rule to apply.

When [P identifies the actual input tag](../../Sonatina/Checks/Hole.lean#L129), the [verified cut](../../Sonatina/Checks/Hole.lean#L133) requires equal fields only for a right input. [Equal inputs](../../Sonatina/Checks/Hole.lean#L143) suffice for either tag. A contract admitting both tags unconditionally requires equality even for a left input. This derivation is specific to the given consumer and observation.

## Refilling a command

Fix a command \(d:\mathrm{Command}\,R\,\Gamma\) and a [dependent specification](sequents.md#execution-and-verification) \(S\) on its environments and results. [`Command.refill`](../../Sonatina/Sequent.lean#L190) requires four pieces of data.

1. A [factorization](../../Sonatina/Core/Hole.lean#L23) with a context \(K:X\to\mathrm{Command}\,R\,\Gamma\), an original filler \(x_0:X\) and evidence \(K(x_0)=d\).
2. A proposed filler \(x:X\).
3. For every environment \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), evidence that running \(K(x_0)\) and \(K(x)\) in \(\rho\) gives equal results of type R.
4. Evidence of \(d \models S\).

The rule [pulls the tests back through the context](../../ARCHITECTURE.md#pulling-observations-back-through-a-context). It uses reconstruction and result equality to transport the original postcondition at the same \(\rho\) and \(h\). The result is evidence of \(K(x) \models S\).

For example, [`equalInputs`](../../Sonatina/Checks/Hole.lean#L67) supplies a factorization at the body of a tensor elimination. It can exchange the two fields when the admission implies that their values coincide. This proof preserves the entire pair and hence works for every continuation. If a caller only observes the [sum of two labels](../../Sonatina/Checks/Hole.lean#L55), exchanging unequal fields also preserves that observation. Such an agreement licenses a [candidate for those tests](../../Sonatina/Checks/Hole.lean#L35). It cannot transport arbitrary postconditions on the entire pair. Discovering a suitable factorization and deriving the admission condition from a given term remain open.

## Conditional return example

For `if word0 then return 263 else return 7`, the [source](../../SonatinaExamples/Branch/Source.lean#L22) observes the selected literal modulo 256. The [compiler client](../../SonatinaExamples/Branch/Source.lean#L48) holds the natural numbers outside the IR. Its command takes a flag of type \(1 \oplus 1\) and returns a reference of that type. The [tests](../../SonatinaExamples/Branch/Source.lean#L69) compare the low bytes of the resulting literals for both flag values.

1. [`initial`](../../SonatinaExamples/Branch/Source.lean#L55) constructs a [case on the flag](../../SonatinaExamples/Branch/Source.lean#L40). The zero arm returns a left reference and the nonzero arm returns a right reference. The [caller](../../SonatinaExamples/Branch/Source.lean#L35) looks up the reference in the literal table. Lean checks [routing for arbitrary closed arms](../../SonatinaExamples/Checks/Source.lean#L32) and [full values before observation](../../SonatinaExamples/Checks/Source.lean#L17). With literals 0 and 1, [reversing the arms](../../SonatinaExamples/Checks/Source.lean#L27) breaks the source contract at zero input.
2. [`alternatives`](../../SonatinaExamples/Branch/Source.lean#L83) compares the observed bytes. When they agree, [`fold`](../../SonatinaExamples/Branch/Source.lean#L73) uses the zero-input literal for both cases. The [closed command](../../SonatinaExamples/Branch/Source.lean#L45) returns unit and its caller supplies the constant. The selected number on the nonzero path changes from 263 to 7. The resulting [candidate](../../Sonatina/Core/Choice.lean#L22) proves agreement on the observable byte. For [42 and 7](../../SonatinaExamples/Checks/Source.lean#L23) the equality fails.
3. [`select`](../../SonatinaExamples/Branch/Source.lean#L86) compares the initial program and any folded candidate under the [backend cost](../../SonatinaExamples/Branch.lean#L51). [`emit`](../../SonatinaExamples/Branch.lean#L44) uses [the absence of a dynamic input](../../SonatinaExamples/Branch.lean#L27) to establish input independence and emit a straight-line return. Otherwise it evaluates the term at both flags. The [backend](../../SonatinaExamples/Branch.lean#L38) chooses whether to share or duplicate the return instructions.

[`BranchCompiler.correct`](../../SonatinaExamples/Branch.lean#L85) covers both objectives, arbitrary calldata and storage, and an initially empty stack and memory at PC zero. With fuel 16, the local opcode machine returns one word, preserves storage and reports the stated path gas bound. [Byte checks](../../SonatinaExamples/Checks/Branch.lean#L39) cover all three layouts. The theorem starts with a parsed expression and ends at opcode execution. Parsing, arbitrary runtime operands and execution of encoded bytes by EVMLean remain outside its scope.

## Supporting results on runs and resources

Two independent calculations inform the [dependent rule for a hole](../../ARCHITECTURE.md#dependent-separation-at-the-hole).

- [`Lift.verify`](../../Sonatina/Checks/Reassociation.lean#L38) transfers partial correctness given a run isomorphism, a map back to source admissions and a map forward on postconditions over corresponding runs. It assumes those maps and does not establish termination.
- [`Rule`](../../Sonatina/Checks/Reassociation.lean#L62) states the obligation for verification under reassociation of three resource fragments. [`Frame.checked`](../../Sonatina/Checks/Reassociation.lean#L110) preserves a particular third heap fragment containing the sum of two values. A rule connecting the effectful execution of a sequent to that resource calculation remains open.
