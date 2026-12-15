# How does a cut construct a verified command?

The compiler manipulates one syntax. A frontend constructs a [`Code` term](../../Sonatina/Sequent/Syntax.lean#L49). Its constructors determine how it runs, how it binds labels and what it proves. An optimizer that changes the program must construct another term and establish the required comparison. The [binding tree](binding.md#where-the-witness-lives-in-the-ir) can be computed when a pass needs to inspect routes.

For example, the [conditional frontend](../../SonatinaExamples/Branch/Source.lean#L83) translates `if word0 then return 42 else return 7` into the following term, omitting the resource split and proof.

```text
cut test(flag) against cases
  zero     → const(7)
  nonzero  → const(42)
```

The [test](../../SonatinaExamples/Branch/Source.lean#L49) has two outcomes, represented by `[[], []]`. Each outcome selects a clause and carries no fields. The [whole command](../../SonatinaExamples/Branch/Source.lean#L70) has one result, `[[word]]`. Either clause supplies it directly. The [emitter](../../SonatinaExamples/Branch.lean#L46) can share or duplicate the return instructions for the same term. See the [execution contract and limits](verification.md#conditional-return-example).

## Deriving the syntax

Start with the producer, consumer and statement judgments of Schuster, Müller, Ostermann and Brachthäuser, [*Compiling Classical Sequent Calculus to Stock Hardware: The Duality of Compilation*](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf#page=6), OOPSLA 2025, §2.1, Figures 1–2. Take the positive data rules and name the constructor arguments, as in §2.2.1. Use an explicit simultaneous substitution as in §2.3.1.

Use the distinction between ordinary execution and label binding in Arjen Rouvoet, Robbert Krebbers and Eelco Visser, [*Intrinsically Typed Compilation with Nameless Labels*](https://doi.org/10.1145/3434303), Proc. ACM Program. Lang. 5 (POPL), Article 22, 2021, §§3.2–3.3 and §5, Figure 5. Their bytecode judgment `Code Γ ψ₁ ψ₂` is a predicate on a co-contextual interface. Sonatina specializes the ordinary input to a row of values and the ordinary output to a sum of rows. It adds a separate static resource index and a dependent specification covering every entry and exit. The sequent constructors and forward restriction below are Sonatina's design.

```text
producer ::= emit(tag, arguments) | activate(command)
consumer ::= ret | cases(tag ↦ command)
code     ::= op(primitive, adaptation)
           | cut(split, producer, preparation, binding, consumer, link)
           | seq(split, code, arguments, forward binding, code, link)
           | subst(split, arguments, code, adaptation)
command  ::= code with no outstanding label imports or exports
```

The [three mutually defined families](../../Sonatina/Sequent/Syntax.lean#L26) are `Producer`, `Consumer` and `Code`. [`Command`](../../Sonatina/Sequent/Syntax.lean#L69) abbreviates the closed judgment. The fields of a clause are its bound variables. Activation exposes a closed command's ordinary exits to another consumer. Clauses and activated bodies can contain further bindings. Their label interfaces must be closed at these two constructors. Open terms compose by `seq`.

## The type of an interaction

Fix a family of value types \(V_t\) indexed by sort codes. A row \(\Gamma\) is a finite list of codes. Write \(E_\Gamma\) for its environment of values. An interface \(P\) is a finite list of rows. Its tags are the **occurrences** of those rows. Thus two nullary alternatives remain distinct. Write \(P_i\) for the row at tag \(i\).

$$
M_P(V) = \sum_{i:\mathrm{Tag}(P)} E_{P_i},
\qquad
E_\Gamma = \prod_{u:\mathrm{Slot}(\Gamma)} V_{\mathrm{sort}(u)}.
$$

[Tag, Message and Sub](../../Sonatina/Sequent/Interface.lean#L25) use the type-valued positions and dependent environments of [Prelude.Indexed](../../Prelude/Indexed.lean). A substitution \(\theta:\Gamma\Rightarrow\Delta\) selects, for each field required by \(\Delta\), an occurrence of that sort in \(\Gamma\). Write \(x[\theta]\) for the result of the simultaneous selection.

A [wire](../../Sonatina/Sequent/Interface.lean#L40) \(w:P\to Q\) stores one target per tag. Its two components give

$$
\rho(i):\mathrm{Tag}(Q),\qquad
\sigma_i:P_i\Rightarrow Q_{\rho(i)},\qquad
w(i,x)=(\rho(i),x[\sigma_i]).
$$

This is the forward map of positions and backward map of directions in Kondyrev and Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=5), arXiv:2509.05462v2, 2026, equation 6 and Remark 3.5. Slots in the table preserve sorts. The one-variable [Wire.hom](../../Sonatina/Sequent/Interface.lean#L64) forgets the sort constraint. For comparison, flatten each heterogeneous value into the common carrier \(\sum_t V_t\) with its sort tag.

Take boxes \((X,P)\) and \((Q,Z)\) in an enclosing box \((X,Z)\), where \(X\) represents the input row. By [§3.2, equation 21](https://arxiv.org/pdf/2509.05462v2#page=19) the total part of the wiring has type

$$
X+(P+Z)\longrightarrow Z+(X+Q).
$$

[Wire.diagram](../../Sonatina/Sequent/Interface.lean#L81) routes the outer entry to the producer, the producer's message through \(w\) to the consumer, and the consumer's exit to the outside. Inclusion into the partial map adds an unused \(1\) summand. [Wire.handoff](../../Sonatina/Sequent/Interface.lean#L93) proves agreement on the middle transfer, including the selected tag and every argument. [Wire.straightDelivers](../../Sonatina/Sequent/Interface.lean#L53) proves identity delivery. A general wire permits arbitrary typed redirection. The [label binding rules](binding.md#one-binary-join) impose additional constraints on which control maps arise from an interface split.

## Judgments and rules

A [contract](../../Sonatina/Sequent/Judgment.lean#L26) on a computation from \(X\) to \(Y\) is a dependent polynomial over the call interface with inputs \(X\) and responses \(Y\). It supplies admissions \(S_0(x)\) and postconditions \(S_1(x,h,y)\) indexed by the particular admission \(h\). This use of polynomials describes the **behavior of a box**. The polynomial \(M_P\) above describes the **fields carried at a port**.

Let \(r\) range over a proof-relevant separation algebra with unit \(\epsilon\). For a [label interface](../../Sonatina/Sequent/Interface.lean#L137) \(K=(E,J)\), the caller can enter through an export in \(E\) and the code can escape through an import in \(J\). Write \(+\) for a tagged alternative. The [specification](../../Sonatina/Sequent/Judgment.lean#L69) covers both kinds of entry and both kinds of exit.

| Judgment | Computational interface | Lean family |
| --- | --- | --- |
| \(r;\Gamma\vdash p:\mathrm{prd}(P,A)\) | \(E_\Gamma\to M_P\) | [Producer](../../Sonatina/Sequent/Syntax.lean#L26) |
| \(r\vdash c:\mathrm{cns}(Q,Z,B)\) | \(M_Q\to M_Z\) | [Consumer](../../Sonatina/Sequent/Syntax.lean#L37) |
| \(r;\Gamma\vdash d:\mathrm{code}(Z,K,S)\) | \(E_\Gamma+M_E\to M_Z+M_J\) | [Code](../../Sonatina/Sequent/Syntax.lean#L49) |

For \(K=([],[])\), `closedSpec` restricts inputs to the ordinary environment, and [`Output`](../../Sonatina/Sequent/Interface.lean#L119) reduces to the ordinary result type. Write \(\mathrm{cmd}(Z,S)\) for this specialization. The arrows allow requests to the language's external interface. The resource \(r\) is a static requirement. Ordinary fields can be selected repeatedly or omitted. Exclusive capabilities must be accounted for separately. A language that encodes an exclusive capability as an ordinary field would allow it to be copied.

**Introduction.** Given a tag \(i\), arguments \(\theta:\Gamma\Rightarrow P_i\) and evidence that \((i,x[\theta])\) satisfies \(A\) at every admitted \(x\), emit that message at resource \(\epsilon\). Activation preserves the resource, input row, exits and contract of the command.

**Primitive command.** [`Code.op`](../../Sonatina/Sequent/Syntax.lean#L53) takes the resource requirement, inputs and exits of a [language operation](../../Sonatina/Sequent/Judgment.lean#L48). A dependent map from the required contract \(S\) to the operation's specification sends admissions forward and postconditions back. The identity map suffices when the contracts agree. A primitive needs no split or label binding. [`Producer.op`](../../Sonatina/Sequent/Syntax.lean#L75) abbreviates activation of this command with the identity map.

**Elimination.** Return at the unit requires evidence that forwarding a message satisfies \(B\). For case analysis, let \(B|_j\) specialize the consumer's input to \((j,y)\), retaining its admission and postcondition.

$$
\frac{\bigl(s;Q_j\vdash d_j:\mathrm{cmd}(Z,B|_j)\bigr)_{j:\mathrm{Tag}(Q)}}
{s\vdash \mathrm{cases}(j\mapsto d_j):\mathrm{cns}(Q,Z,B)}
$$

Each clause may require the same \(s\) because only the selected clause runs. A clause receives exactly its fields. It has no access to the proof of why the producer selected it.

**Direct cut.** If the consumer takes exactly the messages the producer issues, and each alternative feeds its corresponding clause, use [`Command.connect`](../../Sonatina/Sequent/Syntax.lean#L154). Supply the resource split, producer, consumer and a proof of `Fits id`. For each admitted input, admit the producer. For each possible response, admit the matching clause and use its postcondition to establish the required result. [`Fits.direct`](../../Sonatina/Sequent/Syntax.lean#L142) proves that binding matching occurrences in order preserves the tag and fields. This derives the [conditional](../../SonatinaExamples/Branch/Source.lean#L83) from the general cut rule.

**General cut.** Given a producer at \(P\) and a consumer at \(Q\), the compiler supplies three pieces of data.

- The resource split \(e\) accounts for the simultaneous requirements of the two pieces.
- A preparation table \(p:P\to I\) chooses a declared import and prepares its arguments. Many paths can use one import.
- A binding \(w:\mathrm{Comp}(\mathrm{need}(I),\mathrm{offer}(Q),K)\) chooses which imports meet entries, which escape and which entries are public. A closed binding pairs occurrences of equal signatures. It cannot perform arbitrary field selection.

$$
\frac{
\begin{array}{cc}
r;\Gamma\vdash a:\mathrm{prd}(P,A) & s\vdash c:\mathrm{cns}(Q,Z,B)\\
e:\mathrm{Sep}(r,s,t) & \ell:\mathrm{Link}(p,w,A,B,S)
\end{array}
}{
t;\Gamma\vdash \mathrm{cut}(e,a,p,w,c,\ell):\mathrm{code}(Z,K,S)
}
$$

[`Link`](../../Sonatina/Sequent/Judgment.lean#L102) follows the possible executions. On ordinary input `start` admits the producer. After each response `resume` must admit the reached clause and map its postcondition back, or directly justify the escaping result. Public input bypasses the producer. In that case `enter` supplies the consumer obligation from the public admission alone.

For a closed cut, [`Transfer.deliver`](../../Sonatina/Sequent/Interface.lean#L146) composes preparation and binding into a map \(f:M_P\to M_Q\). [`wireDelivers`](../../Sonatina/Sequent/Interface.lean#L165) relates it to an ordinary wire. [`Fits.link`](../../Sonatina/Sequent/Judgment.lean#L118) constructs the link from the ordinary transfer rule. For each input \(x\) and \(h:S_0(x)\), supply

$$
a:A_0(x),\qquad
\prod_{m:M_P}\prod_{u:A_1(x,a,m)}
\sum_{b:B_0(f(m))}
\prod_{z:M_Z}\big(B_1(f(m),b,z)\to S_1(x,h,z)\big).
$$

The consumer admission \(b\) may depend on \(u\). The machine receives only \(f(m)\). The rule must work for every message permitted by \(A\), which can require strengthening a weak producer contract before a valid optimization becomes derivable.

**Forward composition.** [`Code.seq`](../../Sonatina/Sequent/Syntax.lean#L59) retains the resource split and joins the two label interfaces. [`Forward`](../../Sonatina/Sequent/Judgment.lean#L142) excludes right-to-left binding, so execution can pass between the operands at most once. Ordinary completion on the left uses a substitution for the returned tag to enter the right at its ordinary input. A jump can enter a right-hand label directly or escape. Public entry can start on either side. [`Forward.Fits`](../../Sonatina/Sequent/Judgment.lean#L214) requires admission at the actual start and an obligation for each possible handoff or exit.

**Substitution.** For a body at row \(\Delta\) with contract \(T\), supply \(\theta:\Gamma\Rightarrow\Delta\), a split \(\mathrm{Sep}(\epsilon,s,t)\) and a [DepPoly.Map](../../Prelude/Container/Section.lean) from \(S\) to \(T\) restricted along [`Input.select`](../../Sonatina/Sequent/Judgment.lean#L64). It selects the ordinary fields and passes public messages unchanged. The map sends admissions forward and postconditions back. The split preserves the outer resource index even when the algebra's unit law gives only an equivalence between \(s\) and \(t\).

## Execution and verification

[`Code.eval`](../../Sonatina/Sequent/Syntax.lean#L89) interprets a term in [Free](../../Prelude/Container/Free.lean). [`Code.verified`](../../Sonatina/Sequent/Syntax.lean#L112) derives [ImplDep](../../Prelude/Container/Verified.lean) for that computation. At a cut the evaluator sends the prepared message through the stored binding. The proof uses the link at exactly that response. This uses the dependent bind of C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1, 2026, §5.2.

[`Code.view`](../../Sonatina/Sequent/Projection.lean#L198) gives a primitive an empty label interface and recursively follows activated bodies and clauses. A cut adds a jump occurrence for each declared import and an entry for each clause. A sequence joins the two views using its binding. Substitution preserves the view. Its leaves mark label occurrences and empty boundaries. The arguments, instructions and evidence stay in the command. [`routeView` and `enterView`](../../Sonatina/Sequent/Projection.lean#L257) prove that decoding the projected destination at a cut, with the prepared fields supplied, recovers the operational transfer. A change to the tree alone supplies no replacement code.

A closed provider satisfying the declared request specification yields the promised result on each admitted input. [runOpen](../../Sonatina/Checks/Universes.lean#L219) covers either kind of entry. [runReduced](../../Sonatina/Checks/Universes.lean#L112) specializes this theorem after a rewrite. The sort codes, values, resource carrier, operation codes, requests, replies and evidence have independent universe parameters. Contracts in one syntax share a pair of levels for admissions and postconditions so that recursive subterms inhabit the same family. The external request contract has its own pair.

## Cutting a known constructor against cases

Only a closed cut can discard all unselected clauses here. An unselected public clause could still be called from outside. Let \(f\) be the composed wire and suppose \(f(i)=(j,\sigma_i)\). The producer issues a known tag \(i\) using arguments \(\theta\). The cut selects clause \(j\) and composes the field selections.

$$
\langle\mathrm{emit}(i,\theta)\mid_f\mathrm{cases}(d)\rangle_e
\longrightarrow
\mathrm{subst}(e,\theta[\sigma_i],d_j).
$$

[betaMap](../../Sonatina/Sequent/Cut.lean#L36) derives the substitution rule's evidence from the producer proof and the original link. It transports the admission and its dependent postcondition map together along the identity \(x[\theta[\sigma_i]]=(x[\theta])[\sigma_i]\) proved by [All.selectSelect](../../Prelude/Indexed.lean#L575). [beta](../../Sonatina/Sequent/Cut.lean#L53) reuses the original split and the selected clause. The output has exactly the same outer judgment. [Rewrite.agrees](../../Sonatina/Sequent/Cut.lean#L30) gives pointwise identity of the open computations, including requests. This strong equation suffices for this rule. Other optimizations can use [contextual equivalence](../../ARCHITECTURE.md#contextual-equivalence).

There is also a logical reading of the **algorithm**. Fix the producer and allow the continuation to vary. In [cutAssembly](../../Sonatina/Sequent/Cut.lean#L104), a continuation contains the preparation, binding, protocols, consumer and its contract. Its type depends on the producer's exits. Pair the two pieces by dependent separating conjunction, following A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft PhD dissertation, 2021, p. 96, Figure 4.8. The cut uses their particular split.

[reduceWith](../../Sonatina/Sequent/Cut.lean#L115) inhabits [Assembly.Certifies](../../Sonatina/Core/Hole.lean), the dependent separating implication with the following conclusion. For every compatible extension and every link, return a rewrite **of that assembly**. [Command.reduce](../../Sonatina/Sequent/Cut.lean#L120) instantiates it at the supplied continuation. The pass contracts one principal cut at the root and keeps other roots unchanged. It has no global normalization claim.

[`Code.Focus`](../../Sonatina/Sequent/Cut.lean#L159) describes a selected subcommand at a fixed judgment. It supplies reconstruction, a corresponding context on label views and a proof that plugging preserves agreement of requests and results. The available contexts pass through activation, substitution and either operand of a sequence. They compose. A [nested reduction](../../Sonatina/Checks/Sequent.lean#L190) contracts an activated command. Its projected entry count falls from three to one. The surrounding command keeps the same requests and result even though the internal frontier changes.

## A distinguishing client

The [Lean client](../../Sonatina/Checks/Sequent.lean) uses natural numbers as words and a provider whose reply equals its argument. An input flag chooses a tag. Both tags carry the same pair. Querying the provider requires one exclusive capability.

| Transfer | False on \((x,y)\) | True on \((x,y)\) |
| --- | --- | --- |
| Original | first clause queries \(x\) | second clause queries \(y\) |
| Exchange destinations | second clause queries \(y\) | first clause queries \(x\) |
| Exchange destinations and fields | second clause queries \(x\) | first clause queries \(y\) |

On \((\mathrm{false},0,1)\) the redirect returns 1 where the caller requires 0. [noRedirect](../../Sonatina/Checks/Sequent.lean#L145) derives a contradiction from any proposed link under the original contracts. [repairAgrees](../../Sonatina/Checks/Sequent.lean#L121) proves agreement for every input before selecting a provider. Both clauses may require the capability, while [noDoubleUse](../../Sonatina/Checks/Sequent.lean#L152) rules out allocating it to both active sides of a cut. The [known-tag example](../../Sonatina/Checks/Sequent.lean#L157) checks that reduction actually builds a substitution, retains the selected external request and satisfies the outer postcondition.

The [open composition check](../../Sonatina/Checks/OpenSequent.lean#L173) distinguishes an ordinary return that runs an increment from a jump that bypasses it. It verifies both public entries and checks that the jump and the second public entry reach the same clause in the derived tree.

## Can consecutive calls reuse an exclusive permission?

Suppose a call borrows a cell, increments its input and returns the cell with its answer. The caller keeps a separate cell containing \(z\). Calling twice on input \(n\) and adding \(z\) should yield \(n+2+z\) and restore both cells.

The [two-call check](../../PreludeTests/ResourceLens.lean#L313) uses the [resource-sensitive command rule](../notes/resource-polynomials.md). The first reply supplies the second command and a witness that the returned cell combines with the caller's frame. Reversing the order of that split justifies the second issue. The [postcondition of the first call](../../PreludeTests/ResourceLens.lean#L322) supplies evidence for the second admission. [Execution](../../PreludeTests/ResourceLens.lean#L338) proves the result and final ownership for the increment provider. [Simultaneous duplication](../../PreludeTests/ResourceLens.lean#L342) is impossible.

The sequent IR still has a **static** resource split. If both operands require the same exclusive permission, [cut and sequence](../../Sonatina/Sequent/Syntax.lean#L55) require a split that [noDoubleUse](../../Sonatina/Checks/Sequent.lean#L152) refutes. [Link.resume](../../Sonatina/Sequent/Judgment.lean#L106) receives a message and postcondition evidence. It has no rule for combining returned ownership with the retained frame to determine the continuation's resource index. Expressing the two calls as separate IR operations requires that rule.

## Engineering limits and proof obligations

- The current lookup cost is linear in the source tag's position. Each destination field walks to its selected slot. Composing two substitutions can take quadratic time in the row width. Reduction selects only one clause. The clause family is a function on a finite domain, so a compiler can enumerate the clauses but has no constant-time lookup guarantee. Measure construction, lookup and retained evidence before choosing an indexed storage format. Evidence in Lean `Type` can occupy memory.
- Specify how each exit accounts for the retained frame, including exits that never resume the caller.
- The diagram theorem covers a single handoff. The proof for an entire nested execution, reconstruction of executable clauses after a [tree rotation](substitution.md) and a focus inside an individual case arm remain open. A clause that needs a caller value must currently receive it as a field.
- Primitive implementations supply well-founded external computations. Recursive labels, first-class consumers, repeated resumption, divergence and a correspondence with an independent small-step interpreter remain open. A terminating interpreter for this fragment places no termination requirement on the proposed general IR.
