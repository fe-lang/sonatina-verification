# Sonatina v2 design proposal

This repository contains the design of a proposed architecture for Sonatina v2
formalized in Lean 4. The proposed architecture is a continuation of the
research pursued in _FY24-1818: Enhancing Security, Efficiency, and Robustness
of Sonatina IR Design through Formal Verification_ research grant awarded by
the Ethereum Foundation in Q4 2024.

The proposal revisits Value State Dependence Graphs (VSDGs) through polynomial
interfaces and premonoidal string diagrams. Its central problem is
sequentialization: turning program dependencies into efficient executable code
by choosing operation order, control flow, sharing, duplication, and storage.

The working hypothesis is that separating unordered dependence structure from
explicit polynomial control-flow realizations (`Int(Poly_*)` and `Para_×`) can
make sequentialization compositional and target-aware, retaining VSDG's
optimization freedom while providing systematic operations for constructing and
comparing sequential implementations.

# Libraries

## Prelude

A general-purpose constructive Lean 4 prelude for work on polynomial
interfaces, along with various standard interfaces. It is currently frozen as
the foundational library while the compiler IR architecture is redesigned.

It features a Type-valued identity, decisions, indexed data, Type-valued
relations and loops, containers as polynomial interfaces, computations and
implementations on an interface, and specifications with verified
implementations. Its declarations depend on no axiom, and its evidence
computes. See the [overview of the library](docs/API.md). The documentation
comments in the source describe each declaration.

| Library         | Role                                                                                                  | Axiom dependencies |
| --------------- | ----------------------------------------------------------------------------------------------------- | ------------------ |
| `Prelude`       | Type-valued identity, decisions, indexed data, relations, containers, and dependent evidence          | None               |
| `Prelude.Eq`    | Conversion of Lean's `Prop` equality into Type-valued identity. `import Prelude` does not include it. | None               |
| `Prelude.Axiom` | Optional function extensionality. `import Prelude` does not include it.                               | `Quot.sound`       |
| `Sonatina`      | Layer 1 RVSDG IR, Layer 2 `Int(Poly_*)` + `Para_×` wirings, partial-state semantics, and scheduling   | None (executable)  |
| `Frontend`      | Translation from the Stele syntax of EquiVM to MiniStele and to EVM code, with checks against the EquiVM interpreter | None (executable)  |
| `EvmBridge`     | The machine of the backend and the compiled code against the EVM semantics of EVMLean (theorems in `Prop`) | Those of EVMLean and Mathlib |

## Sonatina

`Sonatina` implements the three-layer architecture from [ARCHITECTURE.md](ARCHITECTURE.md)
incrementally:

- `Sonatina.Signature` — operation signatures over value types and finite linear effect tokens.
- `Sonatina.Semantics` — separation algebra `(Σ, •, ε)` (`SepAlg`, `LawfulSepAlg`) with `∗`, `−∗`, local commands, and the frame rule; partial maps (`PMap`) as the one instance for static effect tokens (`PState`) and dynamic keys (`Heap`, `i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j`); small-footprint operation semantics with three outcomes (result, stop, fault) and commutation of disjoint footprints.
- `Sonatina.Rvsdg` — Layer 1 unordered RVSDG regions + flat pure `select` + declarative order-independent semantics.
- `Sonatina.Wiring` — Layer 2 `Int(Poly_*)` + `Para_×` open control-flow wiring diagrams, exact finite-control trace (`PolyMap.traceExact`), and trajectory execution.
- `Sonatina.Schedule` — straight-line schedule enumeration, Layer 1 → Layer 2 live-bypass compilation, and universal soundness (`toWiring_sound`, `schedules_agree`).
- `Sonatina.Plan` — bottom-up acyclic symbolic realization DAG (`Plan`), universal live-bypass + `∇` tail-sharing lowering (`Plan.toWiring`), and universal soundness (`Plan.toWiring_sound`).
- `Sonatina.Proceduralize` — demand analysis (`Demand`, `Region.computeDemand`), general Layer 1 → Layer 2 proceduralization (`Strategy.speculative`, `Strategy.duplicating`, `Strategy.callByNeed` with `γ`-ordering and `∇` tail sharing), constructive static plan verifier (`Plan.verify`), and universal non-strict / speculative soundness (`verify_sound_nonstrict`, `verify_sound_speculative`).
- `Sonatina.Certify` — direct Layer 2 symbolic verifier (`WiringDiagram.certifyPure` with must-demand anticipation, operator sharing on different operands, explicit `MOV` boxes, and multi-case `Para_×` bypasses), universal soundness (`certifyPure_sound_nonstrict`, `certifyPure_sound_speculative`), and the formal proof of `NOTES.md` Observation N2 (`untagged_four_op_obstruction`).
- `Sonatina.Cost` — explicit register-machine cost model (`RegStaticCost`, `RegPathCost`) and parameterized EVM stack-machine cost model (`EvmOpCost`, `EvmStaticCost`, `EvmPathCost`, including `DUP`/`POP`/`SWAP` wire adaptation, `JUMPI`/`JUMPDEST`, `Para_×` stored-continuation tag overhead, and `DUP16` reachability).
- `Sonatina.Iteration` — relations with numbered exits (`ExitRel`) with sequence, iteration, and exit renaming; the loop of a flagged body (`ThetaRun`); a result and a stop of the whole run in one algebra.
- `Sonatina.Trajectory` — relational runs of a Layer 2 diagram one box at a time, to an exit (`Runs`) or to an operation that stops the run (`Stops`), and embeddings of diagrams that transfer runs.
- `Sonatina.Control` — control combinators of wiring diagrams (`wire`, `opBox`, `branch`, `seq`, `iterate`, `cond`) with the relation of each result from the relations of its parts.
- `Sonatina.Sequential` — sequential runs of a Layer 1 region with `op`, `select`, `gamma`, and `theta` along a schedule policy, with a result or a stop (`RunSeq`).
- `Sonatina.Lowering` — `Region.lowerRegion`, the Layer 1 → Layer 2 lowering of a region with `op`, `select`, `gamma`, and `theta` along a schedule policy, and its simulation for runs with a result and runs that stop (`lowerRegion_runs`, `lowerRegion_stops`).
- `Sonatina.Sharing` — homomorphisms of wiring diagrams and three checked passes with the runs of their input: `share` (tail sharing), and on one loop of the diagram, a set of its boxes, `unpeel` (first round outside the loop) and `unroll2` (two rounds for a back edge).
- `Sonatina.Motion` — Layer 1 rewrites that move an operation out of a sub-region, each with the sequential runs of its input: `hoistTheta` (loop-invariant code motion), `rotateTheta` (software pipelining), `hoistGamma` (speculation above a `gamma`), `atBranch`.
- `Sonatina.LoopForms` — `Region.realize` (motion, lowering in table order, sharing, unfolding) with its soundness `realize_rel`; the seven loop realizations of Lawrence §5.4 (Figs. 5.8–5.10) as choices of the motion and the unfolding on `whileLoop1Region` and `whileLoopInvRegion`. Each loop of a diagram has its own unfolding (`Unfolding.andThen`).
- `Sonatina.Scoped` — regions in scope (`Region.ScopedAt`: each reference is an argument or an output of an earlier node, with the lengths of each node form, to a depth of sub-regions) and the totality of the lowering in table order on them (`lowerRegion_total`).
- `Sonatina.Word` — the word modulus `2 ^ 256` and `wrap256`.
- `Sonatina.EvmOps` — the EVM signature of Layer 1 (`evmSig`): word arithmetic, `callvalue`, storage slots and bounds-checked arrays as effect tokens, an `exit` token for the operations that stop (`assertNonZero`, an array index out of its bound), and the semantics `evmOpSem` with its laws (`evmOpSem_lawful`, `evmOpSem_progress`, `evmOpSem_outArity`).
- `Sonatina.MiniStele` — MiniStele, a source language of wrapping 256-bit words with local variables, storage slots, arrays, `require`, conditionals, and loops: expressions (`evalSExpr`), the big-step relation of statements with results and reverts (`ExecSStmt`), a run with a bound on the rounds of each loop whose results are results of the relation (`runSStmt`, `runSStmt_sound`), and functions with parameters and returned words (`SFun`).
- `Sonatina.MiniSteleCompile` — `compile`, MiniStele → Layer 1: a conditional expression with two pure arms is a `select`, each other conditional is a `gamma`, a loop is a `theta` under a `gamma` on the first test, and a division or a remainder has an `assertNonZero` on its divisor.
- `Sonatina.MiniSteleSound` — `compile_sound`: each MiniStele run, with a result or a revert, is a sequential run of the compiled region in table order with the same local variables and storage, or a stop.
- `Sonatina.MiniSteleLower` — `lower`, MiniStele → Layer 2: each compiled region is in scope (`compile_scoped`), each statement has a diagram (`lower_total`), a result is a run of the diagram to exit `0` (`lower_runs`), and a revert is a run that stops (`lower_stops`).
- `Sonatina.EvmCode` — the EVM opcodes of the backend (`Opcode`), the bytes of a program of opcodes (`encode`, `codeBytes`), the positions of its opcodes (`offset`, `indexAt`), and the valid targets of its jumps (`jumpTarget`).
- `Sonatina.EvmMachine` — a machine for programs of opcodes (`Machine`, `Machine.step`): a stack of at most 1024 words, a memory of words that `MSTORE` extends at its end, storage, the value and the data of the call, `RETURN` of the memory, `REVERT` with no data, and a bound of the gas of each step (`Machine.gasBound`, the largest gas for `SLOAD` and `SSTORE`); runs with the sum of the bounds (`Machine.Reaches`, `Machine.Ends`) and the executable run (`Machine.run`, `run_sound`).
- `Sonatina.Separation` — proof-relevant separation algebras with their laws up to an equivalence (`PRSA`: `Eqv`, `Sep`, `unit`, `idLeft`, `idLeftInv`, `comm`, `assoc`, `resp`) and the connectives of their logic (`PRSA.Emp`, `PRSA.Star` with `comm`, `assoc`, `map`), after Rouvoet, Krebbers, Visser, "Intrinsically Typed Compilation with Nameless Labels", POPL 2021, §4.
- `Sonatina.Label` — label interfaces `K = (E, I)` over bags: disjoint separation `Split` (`⊔`) and separation with overlap `Cover` (`∪`) as one family `Sep`, `Binds`, the composition `Comp K₁ K₂ K` (`K₁ • K₂ ≃ K`) in the four relations of the paper (§3.2), its laws, and the instance `PRSA (Intf α)`.
- `Sonatina.LabelLink` — maps of the label type (`Comp.map`), data over a bag and their transport along a composition (`Comp.exports`, `Comp.importsLeft`, `Comp.importsRight`: the environments of the translation of labels to addresses), the theorems that each composition carries data that are a function of the label to the same data (so over `Comp.resp`, `Comp.comm`, `Comp.assoc`) and that the transport reads the positions of a witness only, and the composition of two interfaces with named labels (`Comp.link`).
- `Sonatina.Listing` — the signature of a machine code with jumps (`Target`), code points with labels (`Point`), the stack shapes of a listing (`wellShaped`), the addresses of its labels (`labelOffset`), and its machine code (`assemble`).
- `Sonatina.Bytecode` — intrinsically typed co-contextual bytecode over a `Target` (Rouvoet, Krebbers, Visser, POPL 2021, §5): instructions as predicates on label contexts (`Own`, `Instr`), code points as predicates on interfaces (`Export`, `Import`, `Code`), the indexed Kleene star over a `PRSA` (`IStar`), `Bytecode ψ₁ ψ₂ K`, `freshLabel`, `append` by `PRSA.assoc`; the typed form of a listing (`Bytecode.ofListing`, composition by `Comp.link`), the erasure of the names of labels (`Bytecode.erase`), the translation of labels to addresses (`Bytecode.emit`), and `Bytecode.resolve` for closed bytecode only. `resolve_erase_eq_assemble`: the machine code of closed nameless bytecode is the assembly of its listing at the addresses of its labels.
- `Sonatina.EvmTarget` — the EVM as a `Target` (`evmTarget`): stack shapes of words and of label addresses (`Entry`), the opcodes as the instructions with no label, and a jump, a jump on a flag, and the push of an address as the instructions with a label (`EvmJump`, a `PUSH2` of the address; a binder is a `JUMPDEST`). The address of a label is a valid jump target of the machine code (`jumpTarget_label`).
- `Sonatina.EvmProgram` — runs of the machine on a part of a program (`CodeAt`, `Machine.Goes`), a lemma for the step of each opcode and for the three ends of a run, and `shuffle`, the `DUP`/`SWAP`/`POP` code of a rearrangement of the top of the stack, with `shuffle_goes`.
- `Sonatina.EvmLower` — the lowering of a Layer 2 diagram to a listing of EVM code (`lowerDiagram`), from a table of the code of the operations (`OpCode`): a block with a label for each box and bypass case, the code of each route as a shuffle and a jump, a jump on the flag at a branch box, and one copy of the code of an operation box with several bypass cases, with the address of the code after it on the stack (the `Para_×` form). `evmOpCode` is the table of `evmSig`; a storage operation, an assertion, and an index out of its bound revert in place.
- `Sonatina.EvmLowerSound` — the lowering preserves runs, as a forward simulation, generic in the signature, the semantics, the encoding of values as words, and the relation of the state to the storage (`OpCode.Sound`): `lowerDiagram_runs` (a run of the diagram to its exit is a run of the machine through the code of the diagram, in any program that has the listing with its labels at their addresses) and `lowerDiagram_stops` (a run that stops is a revert). For `evmSig`: a storage layout (`Layout`), its decidable check (`Layout.ok`: keys below `2 ^ 256`, each array within `2 ^ 256`, regions pairwise apart), the relation of a layout (`Layout.Rel`), the keys that a layout owns (`Layout.Owns`: the keys of its slots and of its arrays), and `evmLower_runs`, `evmLower_stops`. The storage after a run is in the relation of the layout to the final state, and it has the word of the storage before the run at each key that the layout does not own.
- `Sonatina.EvmFallthrough` — fallthrough of a listing of EVM code: `fallthrough` removes each jump to the label that the next code point binds, and the binder after such a jump when the listing has no other reference to its label. `Elides` is the relation of a listing to a listing with such removals (`elides_fallthrough`); it keeps the stack shapes (`listingPost_fallthrough`, `wellShaped_fallthrough`), each reference stays bound (`fallthrough_closed`), and the listing has no more bytes (`Elides.size_le`).
- `Sonatina.EvmFallthroughSound` — fallthrough preserves the runs of the machine, as a forward simulation: for `Elides l l'`, a run of `assemble l` to an end is a run of `assemble l'` to the same end with a bound of the gas that is not larger (`Elides.ends`; `fallthrough_ends` for `fallthrough l` between two listings). The first listing binds no label two times and has fewer than `2 ^ 16` bytes; the second binds each label of its references and has a type. The two stacks are related at a stack shape (`Elides.StackRel`): equal words at an entry `word`, and the two addresses of one label at an entry `ret k`.
- `Sonatina.EvmFunction` — the machine code of a call, as one closed typed bytecode: the entry (the test of `CALLDATASIZE` with a jump to a shared `REVERT`, the arguments by `CALLDATALOAD` from the position `4 + 32 * i`, the word `0` for each local variable), the listing of a lowered diagram with fallthrough, and the exit (`MSTORE` of each returned variable and `RETURN`, or `STOP`). The parts are joined by `freshLabel`, `Bytecode.append`, `Bytecode.closedThen`, and `Bytecode.thenClosed` (`frameCode`, `wrapCode`), and the opcodes are `Bytecode.resolve` of the bytecode with no names (`compileDiagram`; `compileFunction`, `functionBytes` for a MiniStele function). `compileFunction_eq_some`: the code is `assemble` of the listing of the three parts, which binds no label two times and has a type from the empty stack.
- `Sonatina.EvmFunctionSound` — the machine code of a MiniStele function runs the calls of the function, from the first opcode with no word on the stack and no word in the memory, on the argument words of the data of the call (`CallData.args`). With a checked layout that covers the function (`Layout.ok`, `Layout.coversFunction`): a call with returned words is a run that returns these words, with the storage in the relation of the layout to the storage of the result and with the word of the storage before the call at each key that the layout does not own (`compileFunction_returns`), and a call that reverts is a run that ends with a revert (`compileFunction_reverts`). A call with data shorter than the selector and the arguments reverts (`compileFunction_short`). `compileDiagram_returns`, `compileDiagram_reverts`, and `compileDiagram_short` are the same theorems for the machine code of a diagram of `evmSig` and its runs. The proof joins the runs of the entry and of the exit (`FramePlaced`), the run theorems of the lowering for the diagram of the body, and `fallthrough_ends`.
- `Sonatina.Checks.M1`, `Sonatina.Checks.M2`, `Sonatina.Checks.M3` — Milestone M1–M3 kernel checks and `#print axioms` audits.
- `Sonatina.Checks.Separation` — kernel checks of the separation algebra on both tiers (frame rule, alias separation, guarded commutation of a write past a read) and the `#print axioms` audit of `Sonatina.Semantics`.
- `Sonatina.Checks.LoopForms` — kernel checks of the seven loop realizations on a signature with an operation that stops (regions after the motions, boxes, results, and operation counts of runs), of the unfolding of one loop of a region with two loops and of the inner and the outer loop of a nest, and the `#print axioms` audit of `Sonatina.Sequential`, `Sonatina.Control`, `Sonatina.Lowering`, `Sonatina.Sharing`, `Sonatina.Motion`, and `Sonatina.LoopForms`.
- `Sonatina.Checks.MiniStele` — kernel checks of compiled MiniStele statements (a division by zero in an arm of a conditional that a run does not take, a pure conditional, a storage read under a conditional, loops, storage slots with a test of the call value, an array with its bound, a sum that wraps): regions, diagrams, runs of the diagrams and of the statements, the commutation of the reads and writes of arrays (on two arrays, or at two indices of one array) on each storage, and the `#print axioms` audit of `Sonatina.Word`, `Sonatina.EvmOps`, `Sonatina.MiniStele`, `Sonatina.MiniSteleCompile`, `Sonatina.MiniSteleSound`, `Sonatina.MiniSteleLower`, and `Sonatina.Scoped`.
- `Sonatina.Checks.EvmMachine` — kernel checks of the bytes, positions, and jump targets of programs and of runs of the machine (a sum, a storage write, a revert, a loop, each arithmetic operation), and the `#print axioms` audit of `Sonatina.EvmCode` and `Sonatina.EvmMachine`.
- `Sonatina.Checks.Label` — kernel checks of the label algebra at arbitrary labels (associativity on two compositions and on eight labels, the two contractions of an import and no contraction of an export, linking, transport of data) and the `#print axioms` audit of `Sonatina.Separation`, `Sonatina.Label`, and `Sonatina.LabelLink`.
- `Sonatina.Checks.Bytecode` — kernel checks of the typed bytecode on a small target: a conditional and a loop through `ofListing`, the loop from `freshLabel` and the laws of the algebra with no names (at arbitrary labels), two binders of one label type after `erase`, a body from a listing between a prefix and a suffix joined by `freshLabel`, the rejected listings (a reference with no binder, a binder with no reference, a name bound two times, a jump to another shape, code after an instruction that does not continue), and the `#print axioms` audit of `Sonatina.Listing` and `Sonatina.Bytecode`.
- `Sonatina.Checks.EvmLower` — kernel checks of the lowering on four diagrams of `evmSig` (an increment, a loop, a branch whose arms share an addition, an update of a slot and of an array with an assertion): the opcodes and bytes, runs of the machine on the code against runs of the diagram (output words, storage, reverts), the layout checks, the theorems at the storage update, and the `#print axioms` audit of the four lowering modules.
- `Sonatina.Checks.EvmFallthrough` — kernel checks of fallthrough: four small listings (a removed jump with its binder, a removed jump whose binder has one more reference, a binder that no point jumps to, a jump before the binder of another label), the points, binders, jumps, and bytes of three lowered diagrams before and after the pass, runs of the machine on the two codes with the same end and the two bounds of the gas, `fallthrough_ends` at two diagrams with each condition by computation, and the `#print axioms` audit of the two fallthrough modules.
- `Sonatina.Checks.EvmFunction` — kernel checks of the code of a call for five MiniStele functions and one diagram: the opcodes of the entry and of the exit, the number of the opcodes and of the bytes of each machine code, the bytes of the listing before fallthrough, runs of the machine from the empty stack, the position `0`, and the empty memory against the runs of the function (returned words, storage, a revert in the body, a revert on short data), the functions with no code, and the `#print axioms` audit of `Sonatina.EvmFunction`.
- `Sonatina.Checks.EvmFunctionSound` — kernel checks of a layout (`Layout.ok`, `Layout.coversFunction`, the keys of `Layout.Owns`) and of the argument words of a call, the three run theorems of a function at the machine code of a function with a storage write, with the code, the check of the layout, and the coverage by computation, a key that the layout does not own with its word after a call, the run theorem of a diagram with the layout of no slot and no array (the storage has each word that it has before the call), and the `#print axioms` audit of the definitions and of the theorems.
- `Sonatina.Checks.EvmCost` — kernel checks of the EVM programs of thirteen diagrams, the seven loop realizations of `Sonatina.Checks.LoopForms` and the six arrangements of Lawrence Fig. 5.7 of `Sonatina.Checks.M3`: the EVM code of the operations of the two signatures (`loopOpCode`, `fig57OpCode`), and for each diagram the row of the cost table (`Row`: boxes, opcodes, bytes, the `JUMP` opcodes to an address from the stack, the `JUMP` opcodes to the next opcode, and the runs of the machine with the bound of their gas against the runs of the diagram), the `JUMP` and `JUMPI` opcodes that the runs of the three unfoldings of a loop execute, and the shared code of the `Para_×` arrangement.

## Frontend

`Frontend` translates the Stele syntax of EquiVM to MiniStele, and compiles a transition of a contract to EVM code with the backend of `Sonatina`. `Sonatina` does not import it.

- `Frontend.Stele` — `elabFunction`, the translation from the Stele syntax of EquiVM to MiniStele functions for the fragment of `uint256` and `bool` locals, `uint256` and `uint256[n]` storage in the Solidity layout, the value of the call, arithmetic under `uint256(…)` casts, `require`, conditionals, and loops; a program out of the fragment has an `Error` as data.
- `Frontend.StorageLayout` — the storage layout of a contract as a `Layout` of the backend (`layoutOf`). The places of `elabLayout` follow one another, so the layout passes the check `Layout.ok` when the storage ends below the key `2 ^ 256` (`elabLayout_ok`).
- `Frontend.Compile` — `compileTransition`, the machine code of a transition of a contract: its MiniStele function, the layout of the storage of the contract, and the opcodes of `compileFunction` (`transitionBytes` for the bytes), or the reason for which there is no code as data (`CompileError`). The layout of a machine code is a checked layout that covers the function (`compileTransition_eq_ok`), so the run theorems of the function hold for the code with no condition on the layout (`transition_returns`, `transition_reverts`, `transition_short`).
- `Frontend.Checks.Functions` — a contract in the Solidity notation of EquiVM, the runs of its translated functions and of their Layer 2 diagrams, and the programs that the translation rejects.
- `Frontend.Checks.Agreement` — each run of a translated function against the run of its transition by the executable semantics of EquiVM (`Stele.Interp`): equal returned words and storage slots, or a revert in the two.
- `Frontend.Checks.Compile` — the opcodes and the bytes of the machine code of each transition of the contract, the layout of its storage, and each reason for no code: a program that the translation rejects, storage that the layout does not have, storage that ends at the key `2 ^ 256`, and a returned variable out of the reach of `DUP16`.

## EvmBridge

`EvmBridge` relates the machine of the backend, and the machine code of functions and of transitions, to the EVM semantics of EVMLean. It imports Mathlib and the step lemmas of EquiVM. `Sonatina` does not import it.

- `EvmBridge.Machine` — the machine of `Sonatina.EvmMachine` against the EVM semantics of EVMLean on the bytes `codeBytes`: the EVM decodes the bytes at the position of each opcode (`decode_codeBytes`), each valid target is in `D_J` (`D_J_contains`), each step of the machine is a step `Xstep` within its bound of the gas (`step_next`, `step_returned`, `step_reverted`), and each run of the machine to its end is a run of `X` and of the code execution function `Ξ` from an empty stack and an empty memory to the same returned bytes and storage or to a revert, or the gas is below the bound of the run and the EVM has no gas left (`ends_evm`, `Xi_ends`, and with enough gas `ends_evm_of_gas`, `Xi_ends_of_gas`).
- `EvmBridge.Function` — the bytes of the machine code of a MiniStele function run the calls of the function by `Ξ` of EVMLean, in an execution environment with the bytes as its code, the value of the call, and the arguments in the data of the call after the four bytes of the selector: a call with returned words is a success whose output is the bytes of these words, with the storage of the account in the relation of the layout to the storage of the result and with the word of the storage of the account before the call at each key that the layout does not own (`function_Xi_returns`); a call that reverts, and a call with short data, is a revert with no output (`function_Xi_reverts`, `function_Xi_short`). Each end is with a bound of the gas (`XiRuns`): with a gas of at least the bound, which has the bounds of `SLOAD` and `SSTORE`, `Ξ` comes to the end (`XiRuns.of_gas`), and with less gas it comes to the end or has no gas left.
- `EvmBridge.Transition` — the same three theorems for the machine code of a transition of a Stele contract (`transition_Xi_returns`, `transition_Xi_reverts`, `transition_Xi_short`), with the layout of the storage of the contract. `transition_Xi_returns` gives the word of the storage of the account after the call at each key: the keys of the layout by `Layout.Rel`, and each other key with its word before the call.
- `EvmBridge.Checks.Machine` — instances of `Xi_ends_of_gas` on each account map and execution environment (a sum, a storage write with `SLOAD` and `SSTORE` in its bound, a revert), and runs of `Ξ` of EVMLean on the bytes of programs against the runs of the machine: returned words, storage slots, reverts, the gas that `Ξ` uses against the bound, and no gas left one unit below the use.
- `EvmBridge.Checks.Cost` — the cost table of the thirteen programs of `Sonatina.Checks.EvmCost`: the gas that `Ξ` of EVMLean uses on the bytes of each program at each run, equal to the bound of the gas of the machine, with no gas left one unit below it. The table is in the module documentation, with the boxes, the opcodes, and the bytes of each program.
- `EvmBridge.Checks.Transition` — each accepted transition of the contract of `Frontend.Checks.Functions` run three times from one call: `Ξ` of EVMLean on the bytes of its machine code, the executable semantics of EquiVM on its body, and the MiniStele function, with equal returned words and storage slots, or a revert in the three; runs of `Ξ` from a storage with words at keys that the layout does not own, with these words at the end; the gas that `Ξ` uses on runs with `SLOAD` and `SSTORE`, no gas left one unit below it, the revert of a call with short data, and the `#print axioms` audit of the three theorems of `EvmBridge.Transition`.

## Status and archive

See [ARCHITECTURE.md](ARCHITECTURE.md) for the current three-layer design
(RVSDG + flat pure `select` → `Int(Poly_*)` + `Para_×` → EVMLean) and
milestones `M1`–`M4`. Milestones `M1`, `M2`, and `M3` are implemented and verified.

The earlier ANF-based `Draft` / `Frontend` feasibility probe and prior design
documents (`CONCEPT.md`, `PLAN.md`, `docs/DESIGN.md`, and
`outputs/compiler-architecture.md`) are archived on the `archive/draft-anf`
branch. [NOTES.md](NOTES.md) retains the research observations (`N1`–`N8`) and
the VSDG / Stele / EVM source contracts.

## Build

Lean 4.29.0 is pinned in `lean-toolchain`.

```sh
lake build    # Prelude, PreludeTests, Sonatina, Frontend, and EvmBridge (including the checks)
```

## LLM Disclosure

The current materials use LLMs to formalize the current proof of concept under
the direction of the author. Once sufficient evidence has been produced it will
be prudent to pursue a hand-written formalization of the design, as an author
must be responsible for the correctness of the design and its formalization.
