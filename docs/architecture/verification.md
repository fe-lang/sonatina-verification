# Lifting reassociation to verification evidence

**Checked fragment.** Reassociation has two independent obligations. A change of decomposition must produce a valid split. [Lift.verify](../../Sonatina/Checks/Reassociation.lean#L39) transfers partial correctness given a comparison of runs and the corresponding admission and postcondition maps. The [conditional return example](#conditional-return-example) shows how the enclosing contract can justify eliminating a test.

## Over a run

Fix a source of inputs \(X\), outcomes \(Y\) and two run families \(F,G:X\to Y\to\mathrm{Type}\). A specification \(P\) over \(F\) consists of an admission family \(P_0(x)\) and a postcondition \(P_1(x,a,y,u)\) indexed by the particular admission \(a\) and execution \(u:F(x,y)\). Its verification type is

$$
\mathrm{Valid}_F(P)=
\prod_{x:X}\prod_{a:P_0(x)}\prod_{y:Y}\prod_{u:F(x,y)}
P_1(x,a,y,u).
$$

This is partial correctness. A compiler also needs evidence that the intended runs exist and that its termination contract holds. For the branch, `deliver` constructs a run and the machine proof supplies a step bound.

Suppose a [change of routing](../notes/displayed-execution.md) supplies \(e_{x,y}:F(x,y)\cong G(x,y)\). Given a target specification \(Q\) over \(G\), the type of the verification lift is

$$
\begin{aligned}
\mathrm{Lift}_e(P,Q)
  &= \sum_{k:\prod_{x:X} Q_0(x)\to P_0(x)}
     \prod_{x:X}\prod_{b:Q_0(x)}\prod_{y:Y}\prod_{u:F(x,y)}\\
  &\qquad P_1(x,k_x(b),y,u)
       \to Q_1(x,b,y,e_{x,y}(u)).
\end{aligned}
$$

The first component pulls a target admission back. The second moves verification evidence forward **over the selected run**. If the target caller supplies a frame, the map of admissions must recover whatever the source proof needs from it. The target postcondition can insist that this same frame survives.

`Lift.verify` derives \(\mathrm{Valid}_F(P)\to\mathrm{Valid}_G(Q)\). Given a target run \(v\), use \(u=e^{-1}(v)\), apply the old verification at \(k_x(b)\), and use the second field. The result initially concerns \(e(e^{-1}(v))\). Transport it along the round-trip identity to obtain evidence for \(v\) itself. This final transport matters whenever the postcondition inspects the run.

This lift is directed. For a reversible presentation change one would also need the reverse lift and coherence of the two transports on the evidence one intends to retain. Run isomorphism alone is insufficient. [`noLift`](../../Sonatina/Checks/Reassociation.lean#L148) refutes a lift when a postcondition demands exactly two administrative transfers and the new route uses one.

## Over a resource split

Let \(a:A(i)\), \(b:B_a(j)\) and \(c:C_{a,b}(k)\). A left-associated [dependent separating conjunction](../../ARCHITECTURE.md#dependent-separation-at-the-hole) has the form

$$
z=\langle\langle a,\sigma,b\rangle,\tau,c\rangle,
\qquad \sigma:i\bullet j\simeq m,\quad \tau:m\bullet k\simeq t.
$$

The PRSA associativity operation computes \(n\), \(\sigma':i\bullet n\simeq t\) and \(\tau':j\bullet k\simeq n\). The [`assoc` constructor](../../Sonatina/Checks/Reassociation.lean#L57) produces

$$
\alpha z=\langle a,\sigma',\langle b,\tau',c\rangle\rangle.
$$

The third piece can depend on both earlier **pieces**. If its type also inspects the intermediate split \(\sigma\), this constructor alone cannot move it. Supply a transport for that dependency or keep it in the obligations indexed by the complete presentation.

Fix \(ab=\langle a,\sigma,b\rangle\). Using [dependent separating implication](../../Prelude/Separation.lean), the type of the rule is

$$
\mathrm{Rule}(ab)=
\mathrm{DWand}\Big(
  (t,z)\mapsto \mathrm{Before}(z)\to\mathrm{After}(\alpha z),
  ab\Big).
$$

This quantifies over the actual compatible extension \(\tau\) and third piece \(c\). Instantiate `Before` and `After` with the appropriate `Valid` types above. Given the run agreement and a `Lift` for every such extension, apply `Lift.verify` inside the wand. Verification now commutes with the specific reassociation chosen by the resource algebra.

In [`Frame.checked`](../../Sonatina/Checks/Reassociation.lean#L205) the third owned cell must contain the sum of the first two values. The witness naming the third heap fragment survives reassociation. This checks the resource law separately from the pure conditional example.

## Conditional return example

The [source](../../SonatinaExamples/Branch/Source.lean#L18) chooses between two literals according to whether the first calldata word is nonzero. Its result is the selected literal modulo 256. For `if word0 then return 263 else return 7`, either path yields 7. A caller that observes the full literal could distinguish the paths.

1. [`initial`](../../SonatinaExamples/Branch/Source.lean#L83) cuts a test against two clauses, each a single constant. [`Program s`](../../SonatinaExamples/Branch/Source.lean#L70) is a closed command whose result must implement source `s`. The resource is the unit and the language has no external requests.
2. [`implements`](../../SonatinaExamples/Branch/Source.lean#L100) proves that the low byte of an executed command agrees with the source at each flag. [`fold`](../../SonatinaExamples/Branch/Source.lean#L107) takes evidence that these bytes agree across flags. It returns a primitive that always supplies the zero arm's operand, with both the original contract and a proof of agreement for each input. The [checks](../../SonatinaExamples/Checks/Source.lean#L16) count two entries before folding and none after. For 42 and 7 the premise is refutable.
3. [`select`](../../SonatinaExamples/Branch/Source.lean#L119) compares the original command with any legal alternative using the [backend cost](../../SonatinaExamples/Branch.lean#L53). [`emit`](../../SonatinaExamples/Branch.lean#L46) recognizes a constant and emits a [straight-line return](../../SonatinaExamples/Branch/Code.lean#L111). Otherwise it evaluates both flag inputs for their operands and chooses a [jump layout](../../SonatinaExamples/Branch/Code.lean#L28) by encoded size or worst model gas bound. Both literals use fixed-width `PUSH1` instructions.

[`run`](../../SonatinaExamples/Branch.lean#L74) relates the emitted opcodes to any such command. [`BranchCompiler.correct`](../../SonatinaExamples/Branch.lean#L87) composes that result with the selected candidate's agreement and the frontend contract. For either objective, arbitrary calldata and storage, and an initially empty stack and memory at PC zero, the local machine returns one word, preserves storage and reports the stated path gas bound with fuel 16. [Byte checks](../../SonatinaExamples/Checks/Branch.lean#L33) cover all three encodings.

The Boolean input is exhaustive for this pure language. The proof starts with a parsed expression and ends at opcode execution. Lowering arbitrary runtime operands and checking the encoded bytes against EVMLean remain open.
