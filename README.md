# Sonatina v2

Sonatina is a **verified optimizing compiler under development in Lean 4**. Our goal is production infrastructure that language and backend authors can share. The first application is compiling smart contracts to the Ethereum Virtual Machine (EVM).

Sonatina lowers [sequent terms](docs/architecture/sequents.md) to [typed EVM fragments](Backend/Evm/Typed.lean). The [same compiler](Backend/Evm/Lower/Compile.lean) handles [sharing across branches](#sharing-across-a-branch), [overwritten stores](#eliminating-an-overwritten-store), [loops with rollback](#loops-and-rollback) and [ERC-20 transfer](#erc-20-transfer). Each example proves what the emitted code does in a local EVM model.

[Design brief](CHARTER.md#core-design-brief) · [Architecture](ARCHITECTURE.md) · [Sequent language](docs/architecture/sequents.md) · [Roadmap](ROADMAP.md) · [Run the examples](#run-the-proof-of-concept)

## What can we learn from the VSDG?

A programmer may already have found a good way to short-circuit a test or share work between branches. A Value State Dependence Graph (VSDG) exposes alternatives by leaving execution order open. [Alan Lawrence](docs/vsdg-sequentialization.md#where-the-source-can-help) describes how to recover short circuits and why it can be worth recording the programmer’s choice.

**Can we keep a good implementation available while searching for a better one?**

1. The planned **frontend** translates the source into an [IR term](ARCHITECTURE.md#from-an-ir-term-to-a-verified-implementation) and establishes how it implements the source program.
2. The **optimizer** proposes rewrites. Each [`Candidate`](Sonatina/Core/Choice.lean) carries a proof that the replacement preserves the [specified observations](ARCHITECTURE.md#contextual-equivalence).
3. The **backend** determines which candidates it can compile. The [shared driver](Sonatina/Driver.lean) retains emitted code and its measurements so the selector can rank successful candidates by target costs.

The examples start with sequent terms. Starting with one fully duplicated conditional, the [sharing pass](Sonatina/Analysis/Fork.lean) discovers four schedules. It operates directly on sequent syntax. Translation to and from a VSDG remains open.

The selector ([`Candidate.choose`](Sonatina/Core/Choice.lean)) proves that its choice minimizes cost among the original and the supplied alternatives. A [bounded experiment](ROADMAP.md#3-test-the-sequentialization-hypothesis) finds both gains and losses from retaining multiple choices with the same compilation budget.

## One language for constructing and changing programs

Sonatina’s intermediate language is an **intrinsically typed sequent calculus expressed in dependent separation logic**. Its formation rules ([`Producer`](Sonatina/Sequent.lean), [`Consumer`](Sonatina/Sequent.lean), [`Command`](Sonatina/Sequent.lean)) follow a pattern inspired by [Schuster et al.](docs/architecture/sequents.md#sources). A producer offers a value. A consumer says what to do with it. A cut connects them to form a command.

```text
Ctx B      = List (Ty B)
Producer L : Ty L.Base → Ctx L.Base → Type
Consumer L : Ty L.Base → Ctx L.Base → Ctx L.Base → Type
Command L  : Ctx L.Base → Ctx L.Base → Type

cut : (Producer L A ∗ Consumer.onInputs L A Δ) Γ → Command L Γ Δ
```

The [signature](docs/architecture/sequents.md#judgments-and-rules) L names base types and separates pure operations from effectful ones. A [`Model`](Sonatina/Sequent.lean) gives these symbols meaning. An [Elgot model](docs/architecture/sequents.md#which-loop-outcomes-count) also interprets loops. The same term can run under different interpretations ([`LargeSharing.interpret`](Sonatina/Checks/Universes.lean)). Following [Rouvoet](docs/architecture/sequents.md#judgments-and-rules), each judgment records its exact input context Γ. In Gentzen order, `Command L Γ Δ` reads Γ ⊢ Δ. A producer is pure. A consumer or command can also name alternative exits Δ. For example, `var : Producer L A [A]` reads one input and `covar : Consumer L A [] [A]` forwards its argument to one exit. The enclosing covers identify those occurrences within the whole term. [`Sequent.contexts`](Sonatina/Sequent.lean) combines the two covers as a `PRSA (Ctx L.Base × Ctx L.Base)`.

At a cut, the separating conjunction `∗` routes each input to the producer, the consumer or both. In a [case](docs/architecture/sequents.md#when-do-two-subterms-use-the-same-inputs), each arm records its exact input and exit supports. Only the selected arm runs. The interpreter ([`Command.eval`](Sonatina/Sequent.lean)) and substitution algorithm ([`hsubC`](Sonatina/Sequent.lean)) use those same assignments. A `join` binds a local exit to a handler. The other exits bypass it. A [loop](docs/architecture/sequents.md#how-does-a-loop-bind-its-back-edge) uses its head exit for the next state and keeps captured inputs available across iterations.

A [cover](Sonatina/Binding.lean) records which subterms use a value. [`Cover.both`](Sonatina/Binding.lean) lets both children use the same occurrence. Two different occurrences can also name the same storage address. The [private-write analysis](docs/architecture/verification.md#private-writes) checks what the continuation can observe when those addresses alias.

For example, let x and y name two inputs of the same type. Changing only the cover at the pair ([`Exchange.send`](Sonatina/Checks/Sequent.lean)) changes the pair returned at κ.

```text
⟨(x, y) | κ⟩         ⟨(y, x) | κ⟩
```

Both commands are well typed. Whether the optimizer may exchange the fields depends on what the caller observes at κ.

| Continuation and admitted inputs | May the optimizer swap the fields? |
| --- | --- |
| Add the field labels, any inputs | Yes, addition is symmetric ([`swapped`](Sonatina/Checks/Hole.lean)) |
| Return the first field, any inputs | No, the two tags distinguish the orders ([`firstDistinguishes`](Sonatina/Checks/Hole.lean)) |
| Any continuation, inputs known equal | Yes, both orders give the same pair ([`equalInputs`](Sonatina/Checks/Hole.lean)) |

[Aberlé’s dependent polynomial specifications](docs/architecture/sequents.md#execution-and-verification) let a postcondition depend on the evidence that admitted the input. The refill rule ([`Command.refill`](Sonatina/Sequent.lean)) transfers verification between two pure, acyclic commands if they give the same answer in every admitted environment. Other fillings of the same context may have effects.

The compiler [derives proof obligations from the consumer](docs/architecture/verification.md#deriving-obligations-from-a-consumer). The [exchange pass](docs/architecture/verification.md#eliminating-a-nested-exchange) follows nested right arms and checks symmetry only on pairs that can reach the exchange. It retains the original command alongside a certified alternative for cost comparison. A [general traversal](Sonatina/Analysis/Discover.lean) checks edits under all twelve frames. The [graphical interpretation](ARCHITECTURE.md#open-diagrams-and-their-interpretation) remains open.

## Run the proof of concept

From the repository root with [Lean 4.29.0](lean-toolchain), run `lake build`.

### Sharing across a branch

In `if p then f(g(h(x))) else f(g′(h(x)))`, moving `h` before the branch and sharing `f` after it are independent choices. For each of the [four sequent terms](SonatinaExamples/Sharing.lean), [`Lower.compilePureSpilling`](Backend/Evm/Lower/Pure.lean) uses input occurrences and exit bindings to construct [typed EVM fragments](Backend/Evm/Typed.lean). [`assemble`](Backend/Evm/Typed.lean) resolves the jumps and checks immediate widths and stack bounds.

Print the winning program’s byte count, peak stack height and gas bound for each of three objectives.

```sh
lake env lean --stdin <<'EOF'
import SonatinaExamples.Sharing
open Sonatina.Examples.Sharing
#eval [bytes, worst, peak].map fun cost =>
  let a := (select cost).winner.term
  (a.bytes, a.peak, a.gas)
EOF
```

The [comparison table](ROADMAP.md#4-lower-control-transfers-to-typed-bytecode) includes both paths and two composite objectives. [`Sharing.runSelected`](SonatinaExamples/Sharing.lean) covers every ranking of the assembled pool, arbitrary calldata and storage. The byte objective selects the shared program at 48 bytes. Worst-case gas and peak stack both select the original at 70 bytes, three stack words and a gas bound of 89.

### Eliminating an overwritten store

The [storage program](SonatinaExamples/Storage/Source.lean) writes 1 to slot `i`, reads slot `j`, writes 0 to slot `k` and returns the read value. When `i = k` and `i ≠ j`, the first write can disappear. [`Storage.compileFor`](SonatinaExamples/Storage.lean) checks these address conditions on the host. The caller must also own both slots. [`Storage.runGuarded`](SonatinaExamples/Storage.lean) covers a separate on-chain implementation that falls back to both writes when the test fails.

Run the selected code with `i = k = 0` and `j = 1`, then try a read from slot 0. The caller retains slot 2.

```sh
lake env lean --stdin <<'EOF'
import SonatinaExamples.Storage
open Sonatina Sonatina.Examples.Storage

def demo (readKey : Nat) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let cd := CallData.ofWords 0 0 [0, readKey, 0]
  let initial := fun slot : Nat => if slot = 0 then 13 else if slot = 1 then 37 else 19
  let code ← compileFor (admit firstSource deletion).toList (fun a => a.gas) cd
  let (gas, .returned data final []) ← Machine.run cd code code.length (entry initial)
    | none
  return ((encode code).length, gas, readBE 32 data, final 0, final 2)

#eval demo 1
#eval demo 0
EOF
```

The first run gives `some (17, 24233, 37, 0, 19)`. The program returns 37, clears slot 0 and leaves slot 2 at 19. It saves six bytes and reduces the local gas bound by 22,111 ([`Storage.savings`](SonatinaExamples/Checks/Storage.lean)). The second call gives `none` because the read would observe the first write.

[`Storage.runSelected`](SonatinaExamples/Storage.lean) connects [Aberlé’s dependent specifications](docs/architecture/verification.md#how-is-a-request-verified) to the winning program’s execution. For admitted inputs and compatible storage, it preserves the caller’s receipt and excludes accesses to the retained frame at every step.

### Loops and rollback

The [triangular sum](SonatinaExamples/Triangle.lean) carries a counter and accumulator on the stack. A nonzero second calldata word requests a revert. With counter 10 and guard 0, both programs return 55. Unrolling saves 60 model gas at a cost of 22 additional bytes. The [storage countdown](SonatinaExamples/StorageLoop.lean) makes the same unrolling choice, but both layouts pay for a jump after every write. See the [gas estimates and their assumptions](ROADMAP.md#loops-and-rollback).

An [open loop](docs/architecture/sequents.md#how-does-a-loop-bind-its-back-edge) can capture an input and use it on every iteration. [`Payloads.openLoop`](SonatinaExamples/Checks/Lower.lean) adds 3 three times. [`Payloads.capturedJoin`](SonatinaExamples/Checks/Lower.lean) uses the same 3 in the handler after the loop, returning 12. A write to the caller’s slot can disappear from the final state on rollback and still violate the [access contract](docs/architecture/verification.md#what-does-a-selected-storage-loop-certify).

### ERC-20 transfer

The [transfer command](SonatinaExamples/Erc20/Source.lean) reads the call environment, dispatches on the selector and checks the balances. On success it returns the word 1 and emits a `Transfer` event, even on a self-transfer. [`Erc20.transferCorrect`](SonatinaExamples/Erc20.lean) proves the specified updates and reverts for word-sized balances, assuming [distinct slots for distinct participants](SonatinaExamples/Erc20/Compiler.lean). The hash function is a parameter.

Run `python3 scripts/check_evm_bytes.py` to exercise the assembled examples in an [independent bytecode interpreter](scripts/check_evm_bytes.py). It checks access sequences as well as outcomes. The [Cancun bridge](docs/architecture/verification.md#which-encoded-programs-refine-a-cancun-frame) proves payload agreement and a sufficient gas budget for every emitted opcode on terminating, confined traces under its entry assumptions. The [compiled account checks](EvmBridge/Checks/Cancun.lean) cover storage updates, log emission, revert and a static lookup.

## Development and verification

Lean checks [semantic substitution and principal cut reduction](docs/architecture/sequents.md#why-substitution-preserves-the-answer) for any [`LawfulElgotModel`](Sonatina/Sequent.lean). At a pure, acyclic cut the compiler can [derive the exact producer contract](docs/architecture/verification.md#what-must-a-replacement-producer-prove) from the consumer, cover and enclosing specification. It can also [use a supplied contract](docs/architecture/verification.md#verifying-a-pure-cut) when that contract suffices. For one conditional we know [exactly when first projection permits a rewrite](docs/architecture/verification.md#what-does-a-case-require-of-both-arms).

The [prototype audit](docs/notes/prototype-audit.md) gives checked counterexamples and replay commands. The [acceptance criteria](ROADMAP.md#audit-acceptance-criteria) cover execution, resource ownership and the proof connecting an optimized command to the source.

**0.0.x closes with automatic scalar certification.** Given [ABI and storage layout agreement](SteleBridge/Admission.lean), [`SteleBridge.compile_refines`](SteleBridge/Compiler.lean) turns successful compilation into a proof against EquiVM and Cancun EVMLean. The certificate covers arbitrary accounts, both permission modes and every well-typed immutable valuation. For a missing code owner, [persistent and transient reads](EvmBridge/Accounts.lean) return zero and writes leave the account map unchanged. Static write checks still apply.

**0.1.0 requires real-world Stele and EVM parity.** [M7-1](ROADMAP.md#erc20-runtime-and-compiler-comparison-m7-1) certifies EquiVM’s [ERC20 runtime](SteleBridge/Auto.lean) with nested mapping slots and static event checks. Logs and revert payloads are outside the observation. [M7-2](ROADMAP.md#deployment-and-immutable-runtimes-m7-2) compiles [constructor bodies](SteleBridgeAuto/Constructor/Build.lean) and connects their deployed bytes to the same runtime theorem. It covers branches, loops, persistent and transient storage, and fixed-width [immutable patches](SteleBridge/Relocation.lean). [M7-3](ROADMAP.md#external-messages-and-control-flow-m7-3) adds external messages, packed fields and loop exits, with certificates for Caller and SimpleAuction. The [release plan](ROADMAP.md#planned-compiler-milestones) continues with dynamic ABI memory in M7-4 and automatic layout certification at 24 KB in M7-5. Fe region scheduling follows in 0.1.x, then the Fe frontend and production code generation benchmarks in 0.2.0.

The [functional and sufficient-gas proofs](docs/architecture/verification.md#which-stele-runtimes-refine-the-pinned-specifications) cover three pinned specifications. [Truth](SteleBridge/Truth.lean) returns a Boolean, [Pow](SteleBridge/Pow.lean) loops over an unsigned exponent and [Reuse](SteleBridge/Reuse.lean) calls a shared procedure before updating storage. All three cover trailing calldata and static frames. Reuse assumes the executing account exists.

Use `import Sonatina.Sequent` for the IR, `import Sonatina.Core` for compiler operations and `import Backend.Evm` for the target model. The default build excludes both [external oracles](CITATIONS.md#pinned-lean-dependencies). Run `lake build SteleBridge SteleBridgeAuto` for the runtime and deployment proofs and `lake env lean --run scripts/stele_diff.lean` for the separate interpreter comparison. The [full gate](scripts/verify.py) also checks imports, axioms, partitioned kernel replay, bytecode sweeps and stack depth. See the [workspace guidelines](AGENTS.md).

## Acknowledgments and LLM disclosure

Sonatina continues work begun under EF research grant _FY24-1818_.

Current materials use LLMs to formalize the architecture under author direction. Once sufficient evidence is assembled, a hand-written formalization will be pursued to take full authorial responsibility for soundness.
