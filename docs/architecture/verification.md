# What justifies changing a sequent?

A [well-typed term](sequents.md#judgments-and-rules) accounts for every free occurrence. Two such terms can still return different answers. The proof required for a replacement depends on what the caller observes.

## Refilling a command

Fix a command \(d:\mathrm{Command}\,\Gamma\) and a [dependent specification](sequents.md#execution-and-verification) \(S\) on its environments and answers. [`Command.refill`](../../Sonatina/Sequent.lean#L181) requires four pieces of data.

1. A [factorization](../../Sonatina/Core/Hole.lean#L23) with a context \(K:X\to\mathrm{Command}\,\Gamma\), an original filler \(x_0:X\) and evidence \(K(x_0)=d\).
2. A proposed filler \(x:X\).
3. For every environment \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), evidence that running \(K(x_0)\) and \(K(x)\) in \(\rho\) gives equal answers.
4. Evidence of \(d \models S\).

The rule [pulls the tests back through the context](../../ARCHITECTURE.md#pulling-observations-back-through-a-context). It uses reconstruction and answer equality to transport the original postcondition at the same \(\rho\) and \(h\). The result is evidence of \(K(x) \models S\).

For example, [`equalInputs`](../../Sonatina/Checks/Hole.lean#L67) supplies a factorization at the body of a tensor elimination. It can exchange the two fields when the admission implies that their values coincide. This proof works for every continuation. Discovering a suitable factorization and deriving the admission condition from a given term remain open.

## Conditional return example

For `if word0 then return 263 else return 7`, the [source](../../SonatinaExamples/Branch/Source.lean#L23) observes the selected literal modulo 256. Folding the branch changes the context and, on the nonzero path, the full answer from 263 to 7. The compiler compares two [`Program s` values](../../SonatinaExamples/Branch/Source.lean#L69), each with its own context and bindings. The [tests](../../SonatinaExamples/Branch/Source.lean#L88) compare their low bytes for each flag value.

1. [`initial`](../../SonatinaExamples/Branch/Source.lean#L75) constructs a [command](../../SonatinaExamples/Branch/Source.lean#L60) that sends the flag and an ordered pair of words to a [supplied continuation](../../SonatinaExamples/Branch/Source.lean#L56). With literals 0 and 1, [reversing only the split](../../SonatinaExamples/Checks/Source.lean#L26) breaks the source contract at zero input.
2. [`alternatives`](../../SonatinaExamples/Branch/Source.lean#L101) compares the observed bytes. When they agree, [`fold`](../../SonatinaExamples/Branch/Source.lean#L92) passes the zero-input result to an identity continuation. The [new context](../../SonatinaExamples/Checks/Source.lean#L16) has one word and its continuation. The resulting [candidate](../../Sonatina/Core/Choice.lean#L22) carries a proof of agreement at both flag values. For [42 and 7](../../SonatinaExamples/Checks/Source.lean#L22) the equality fails.
3. [`select`](../../SonatinaExamples/Branch/Source.lean#L104) compares the initial program and any folded candidate under the [backend cost](../../SonatinaExamples/Branch.lean#L54). [`emit`](../../SonatinaExamples/Branch.lean#L47) uses [the absence of a leading flag](../../SonatinaExamples/Branch.lean#L27) to establish input independence and emit a straight-line return. Otherwise it evaluates the term at both flags. The [backend](../../SonatinaExamples/Branch.lean#L41) chooses whether to share or duplicate the return instructions.

[`BranchCompiler.correct`](../../SonatinaExamples/Branch.lean#L88) covers both objectives, arbitrary calldata and storage, and an initially empty stack and memory at PC zero. With fuel 16, the local opcode machine returns one word, preserves storage and reports the stated path gas bound. [Byte checks](../../SonatinaExamples/Checks/Branch.lean#L39) cover all three layouts. The theorem starts with a parsed expression and ends at opcode execution. Parsing, arbitrary runtime operands and execution of encoded bytes by EVMLean remain outside its scope.

## Supporting results on runs and resources

Two independent calculations inform the [dependent rule for a hole](../../ARCHITECTURE.md#dependent-separation-at-the-hole).

- [`Lift.verify`](../../Sonatina/Checks/Reassociation.lean#L38) transfers partial correctness given a run isomorphism, a map back to source admissions and a map forward on postconditions over corresponding runs. It assumes those maps and does not establish termination.
- [`Rule`](../../Sonatina/Checks/Reassociation.lean#L62) states the obligation for verification under reassociation of three resource fragments. [`Frame.checked`](../../Sonatina/Checks/Reassociation.lean#L110) preserves a particular third heap fragment containing the sum of two values. A rule connecting the effectful execution of a sequent to that resource calculation remains open.
