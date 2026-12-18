# Where does kernel replay spend time?

Run `lake env lean --run scripts/check_axioms.lean --profile --replay-only` on built modules. Each partition loads its base once. Dependencies are visited before the declarations that use them. A mutual block is charged to the declaration that triggers its replay. The per-module totals exclude loading and the final checks for postponed constructors and recursors. Peak RSS covers the entire worker. The default verification gate continues to call LeanChecker directly.

## What dominates the cost?

The measurements compare the compiled M7-2 modules at `792d96d` with M7-2.5 on the same machine. Profiled runs are separate from ordinary gate and RSS benchmarks. Times include host load and are single observations. Module and declaration ranks are independent. Times are integer microseconds, with compiler-generated names preserved.

- **Core.** [`Machine.run_succ`](../../Backend/Evm/EvmMachine.lean) proves the step equation for a cursor that advances along the remaining instructions. Taken jumps still seek their destinations. Related closed execution checks share one kernel reduction per group, with individual results available by projection.
- **Runtime bridge.** [`Static.target`](../../SteleBridge/Static.lean) produces one monitored artifact. [`Selector.check`](../../SteleBridge/Keccak.lean) specializes short ABI signatures to a single block. The kernel checks the fixed lane schedule by conversion against EVMLean's round on arbitrary lanes. Padding, rotation, round constants and digest encoding use the pinned implementation. Each selector still has a proof of its actual Keccak prefix.
- **Deployment bridge.** [`Template.Ready`](../../SteleBridge/Relocation.lean) records a checked size and relocation list. [`Creation.buildWith_eq`](../../SteleBridgeAuto/Constructor/Build.lean) permits a constructor to link against that summary without evaluating the runtime compiler again.

## core

| M7-2 module | µs | M7-2.5 module | µs |
|---|---:|---|---:|
| `Backend.Evm.Checks.Spill` | 13,114,347 | `Backend.Evm.Checks.Spill` | 7,697,213 |
| `SonatinaExamples.Checks.Erc20` | 11,282,535 | `Backend.Evm.Checks.Spill.State` | 5,264,108 |
| `SonatinaExamples.Checks.StorageLoop` | 8,509,414 | `SonatinaExamples.Checks.StorageLoop` | 4,558,182 |
| `Backend.Evm.Checks.Spill.State` | 6,258,415 | `SonatinaExamples.Checks.Lower` | 4,399,188 |
| `SonatinaExamples.Checks.Lower` | 5,780,575 | `SonatinaExamples.Checks.Storage` | 3,225,573 |
| `SonatinaExamples.Checks.Triangle` | 5,660,365 | `SonatinaExamples.Checks.Triangle` | 2,399,245 |
| `SonatinaExamples.Checks.Sharing` | 5,464,042 | `SonatinaExamples.Checks.Sharing` | 2,358,628 |
| `SonatinaExamples.Checks.Storage` | 4,186,415 | `Backend.Evm.Checks.Calls` | 2,068,825 |
| `Backend.Evm.Checks.Typed` | 2,505,411 | `SonatinaExamples.Checks.Erc20` | 1,918,506 |
| `Backend.Evm.Checks.Calls` | 2,319,358 | `Sonatina.Sequent.Verify` | 1,850,668 |
| `Sonatina.Sequent.Verify` | 2,234,487 | `SonatinaExamples.Sharing` | 1,770,037 |
| `Sonatina.Checks.Sequent` | 1,895,752 | `Sonatina.Checks.Sequent` | 1,640,171 |
| `SonatinaExamples.Sharing` | 1,894,692 | `Sonatina.Sequent` | 1,606,300 |
| `Sonatina.Sequent` | 1,739,149 | `Backend.Evm.Checks.Typed` | 1,560,746 |
| `SonatinaExamples.Stele.Dispatch` | 1,469,037 | `SonatinaExamples.Stele.Dispatch` | 1,407,424 |

| M7-2 declaration | µs | M7-2.5 declaration | µs |
|---|---:|---|---:|
| `Sonatina.Checks.Spill.flatCosts._proof_1_1` | 3,871,096 | `Sonatina.Checks.Spill.State.stored._proof_1_1` | 2,596,927 |
| `Sonatina.Checks.Spill.State.stored._proof_1_1` | 3,073,939 | `Sonatina.Checks.Spill.State.twoRounds._proof_1_1` | 2,375,962 |
| `Sonatina.Checks.Spill.State.twoRounds._proof_1_1` | 2,882,160 | `_private.Backend.Evm.Checks.Spill.0.Sonatina.Checks.Spill.policyCosts._proof_1_1` | 2,341,451 |
| `Sonatina.Checks.Spill.resumeCosts._proof_1_1` | 2,848,777 | `_private.Backend.Evm.Checks.Spill.0.Sonatina.Checks.Spill.capturedCosts._proof_1_1` | 2,276,836 |
| `Sonatina.Checks.Spill.memoryPolicy._proof_1_1` | 1,857,516 | `_private.SonatinaExamples.Checks.Erc20.0.Sonatina.Examples.Erc20.Checks.executions._proof_1_1` | 1,862,158 |
| `Sonatina.Examples.Erc20.Checks.distinct._proof_1_1` | 1,570,195 | `Sonatina.Checks.Spill.flatCosts._proof_1_1` | 1,779,380 |
| `Sonatina.Checks.Spill.bypassCosts._proof_1_1` | 1,457,006 | `_private.SonatinaExamples.Checks.Triangle.0.Sonatina.Examples.Checks.Triangle.measurements._proof_1` | 1,149,453 |
| `Sonatina.Examples.Erc20.Checks.zeroQuantity._proof_1_1` | 1,315,092 | `Sonatina.Examples.Checks.StorageLoop.collapseWins._proof_1` | 925,177 |
| `Sonatina.Checks.Spill.stackPolicy._proof_1_1` | 1,304,812 | `Sonatina.Checks.Spill.tensorCosts._proof_1_1` | 906,635 |
| `Sonatina.Checks.Spill.tensorCosts._proof_1_1` | 1,303,447 | `Sonatina.Examples.Checks.StorageLoop.layouts._proof_1` | 881,507 |
| `Sonatina.Examples.Erc20.Checks.overflow._proof_1_1` | 1,295,035 | `Sonatina.Typed.Lower.Calls.Checks.metrics._proof_1_1` | 817,154 |
| `Sonatina.Examples.Checks.StorageLoop.pairedLoop._proof_1` | 1,264,727 | `_private.SonatinaExamples.Checks.StorageLoop.0.Sonatina.Examples.Checks.StorageLoop.paired` | 805,376 |
| `Sonatina.Typed.Lower.Calls.Checks.metrics._proof_1_1` | 1,000,076 | `_private.SonatinaExamples.Checks.Sharing.0.Sonatina.Examples.Checks.Sharing.choices` | 804,178 |
| `Sonatina.Examples.Erc20.Checks.self._proof_1_1` | 989,417 | `SonatinaExamples.Stele.Pow.artifact._proof_1` | 780,680 |
| `Sonatina.Examples.Erc20.Checks.selfInsufficient._proof_1_1` | 988,406 | `_private.SonatinaExamples.Checks.Triangle.0.Sonatina.Examples.Checks.Triangle.objectives._proof_1` | 740,938 |

## SteleBridge

| M7-2 module | µs | M7-2.5 module | µs |
|---|---:|---|---:|
| `SteleBridge.ERC20` | 37,475,185 | `SteleBridge.ERC20` | 11,425,288 |
| `SteleBridge.Fixtures` | 27,167,856 | `SteleBridge.Fixtures` | 6,878,378 |
| `SteleBridge.Selectors` | 18,724,106 | `SteleBridge.Selectors` | 3,410,958 |
| `SteleBridge.Keys` | 2,541,026 | `SteleBridge.Keys` | 1,613,653 |
| `SteleBridge.ReuseGas` | 1,412,448 | `SteleBridge.ReuseGas` | 1,317,870 |
| `SteleBridge.PowGas` | 1,295,562 | `SteleBridge.PowGas` | 1,053,984 |
| `SteleBridge.Pow` | 774,227 | `SteleBridge.Pow` | 777,177 |
| `SteleBridge.Reuse` | 747,238 | `SteleBridge.Reuse` | 748,383 |
| `SteleBridge.Same` | 590,100 | `SteleBridge.Same` | 520,914 |
| `SteleBridge.Truth` | 442,304 | `SteleBridge.Truth` | 460,356 |
| `SteleBridge.Arithmetic` | 259,112 | `SteleBridge.Keccak` | 241,093 |
| `SteleBridge.ElabBinary` | 201,382 | `SteleBridge.Extra` | 140,362 |
| `SteleBridge.Static` | 185,297 | `SteleBridge.Arithmetic` | 132,963 |
| `SteleBridge.Extra` | 164,452 | `SteleBridge.ElabBinary` | 123,765 |
| `SteleBridge.ExtraMath` | 156,723 | `SteleBridge.ExtraMath` | 115,488 |

| M7-2 declaration | µs | M7-2.5 declaration | µs |
|---|---:|---|---:|
| `SteleBridge.Fixtures.vaultAgrees._proof_1_7` | 14,797,471 | `SteleBridge.Fixtures.erc20Runtime._proof_1` | 6,050,792 |
| `SteleBridge.Fixtures.erc20Code._proof_1` | 9,170,285 | `SteleBridge.Fixtures.vaultCode._proof_1` | 1,834,556 |
| `SteleBridge.Fixtures.spinAgrees._proof_1_1` | 5,126,499 | `SteleBridge.Elab.resolve_ok` | 1,555,703 |
| `SteleBridge.gSelector._proof_1_26` | 4,750,927 | `SteleBridge.Fixtures.checkedPowCode._proof_1` | 1,144,798 |
| `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.totalSupplySelector._proof_1_1` | 4,740,661 | `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.transferFromSelector._proof_1_2` | 953,232 |
| `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.transferSelector._proof_1_1` | 4,726,748 | `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.transferSelector._proof_1_2` | 870,815 |
| `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.approveSelector._proof_1_1` | 4,706,595 | `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.allowanceSelector._proof_1_2` | 862,577 |
| `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.allowanceSelector._proof_1_1` | 4,688,585 | `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.approveSelector._proof_1_2` | 856,621 |
| `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.transferFromSelector._proof_1_1` | 4,685,771 | `SteleBridge.truthSelector._proof_1_2` | 855,812 |
| `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.balanceOfSelector._proof_1_1` | 4,669,930 | `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.balanceOfSelector._proof_1_2` | 854,294 |
| `SteleBridge.powSelector._proof_1_25` | 4,658,002 | `SteleBridge.Fixtures.spinAgrees._proof_1_3` | 833,602 |
| `SteleBridge.truthSelector._proof_1_1` | 4,648,513 | `SteleBridge.fSelector._proof_1_27` | 832,858 |
| `SteleBridge.fSelector._proof_1_26` | 4,619,236 | `SteleBridge.powSelector._proof_1_26` | 832,841 |
| `SteleBridge.Fixtures.vaultCode._proof_1` | 4,378,279 | `SteleBridge.Fixtures.vaultAgrees._proof_1_8` | 832,560 |
| `SteleBridge.Elab.resolve_ok` | 2,500,452 | `SteleBridge.gSelector._proof_1_27` | 832,238 |

## SteleBridgeAuto

| M7-2 module | µs | M7-2.5 module | µs |
|---|---:|---|---:|
| `SteleBridgeAuto.Constructors` | 26,964,759 | `SteleBridgeAuto.Constructors` | 5,496,356 |
| `SteleBridgeAuto.Extended` | 12,301,965 | `SteleBridgeAuto.Extended` | 3,979,211 |
| `SteleBridgeAuto.Constructor.Image` | 58,945 | `SteleBridgeAuto.Constructor.Image` | 152,274 |
| `SteleBridgeAuto.Constructor.Loader` | 34,820 | `SteleBridgeAuto.Constructor.Inputs` | 49,502 |
| `SteleBridgeAuto.Constructor.Publish` | 31,837 | `SteleBridgeAuto.Constructor.Build` | 33,920 |
| `SteleBridgeAuto.Constructor.Source` | 31,804 | `SteleBridgeAuto.Constructor.Source` | 32,285 |
| `SteleBridgeAuto.Constructor.Arguments` | 28,674 | `SteleBridgeAuto.Checks.Transient` | 2,525 |
| `SteleBridgeAuto.Constructor.Simulation` | 26,308 | `SteleBridgeAuto.Deploy` | 1,982 |
| `SteleBridgeAuto.Constructor.Inputs` | 21,146 | `SteleBridgeAuto.Transient` | 83 |
| `SteleBridgeAuto.Constructor.Build` | 16,591 | `SteleBridgeAuto` | 0 |
| `SteleBridgeAuto.Constructor.Outputs` | 11,372 | `SteleBridgeAuto.Checks` | 0 |
| `SteleBridgeAuto.Deploy` | 4,901 | — | — |
| `SteleBridgeAuto.Checks.Transient` | 2,597 | — | — |
| `SteleBridgeAuto.Transient` | 82 | — | — |
| `SteleBridgeAuto.Checks` | 0 | — | — |

| M7-2 declaration | µs | M7-2.5 declaration | µs |
|---|---:|---|---:|
| `SteleBridge.Auto.erc20Image._proof_1` | 9,249,821 | `SteleBridge.Extended.image._proof_1` | 2,172,007 |
| `_private.SteleBridgeAuto.Constructors.0.SteleBridge.Auto.Tiny.scaleHash._proof_1_1` | 5,029,909 | `SteleBridge.Auto.tinyImmutableImage._proof_1` | 1,876,240 |
| `SteleBridge.Extended.test_selector._proof_1_4` | 4,939,932 | `_private.SteleBridgeAuto.Constructors.0.SteleBridge.Auto.Tiny.scaleHash._proof_1_2` | 931,608 |
| `_private.SteleBridgeAuto.Constructors.0.SteleBridge.Auto.Tiny.ownerHash._proof_1_1` | 4,765,061 | `SteleBridge.Extended.test_selector._proof_1_5` | 930,277 |
| `SteleBridge.Extended.peek_selector._proof_1_1` | 4,717,373 | `SteleBridge.Extended.peek_selector._proof_1_2` | 852,608 |
| `_private.SteleBridgeAuto.Constructors.0.SteleBridge.Auto.Tiny.quoteHash._proof_1_1` | 4,677,386 | `_private.SteleBridgeAuto.Constructors.0.SteleBridge.Auto.Tiny.ownerHash._proof_1_2` | 834,234 |
| `SteleBridge.Extended.image._proof_1` | 2,625,136 | `_private.SteleBridgeAuto.Constructors.0.SteleBridge.Auto.Tiny.quoteHash._proof_1_2` | 831,985 |
| `SteleBridge.Auto.tinyImmutableImage._proof_1` | 2,504,197 | `SteleBridge.Auto.erc20Image._proof_1` | 654,139 |
| `SteleBridge.Auto.ctorTruthImage._proof_1` | 455,798 | `SteleBridge.Auto.empty_runtime._proof_1_1` | 112,317 |
| `SteleBridge.Auto.ctorStoreImage._proof_1` | 115,603 | `SteleBridge.Auto.ctorStoreImage._proof_1` | 112,236 |
| `SteleBridge.Auto.empty_runtime._proof_1_1` | 115,319 | `SteleBridge.Auto.ctorTruthImage._proof_1` | 51,704 |
| `_private.SteleBridgeAuto.Constructor.Image.0.SteleBridge.Creation.slice_len._proof_1_3` | 20,909 | `_private.SteleBridgeAuto.Constructor.Image.0.SteleBridge.Creation.slice_len._proof_1_3` | 19,796 |
| `SteleBridge.Creation.simulation` | 16,927 | `SteleBridge.Auto.erc20Deployment` | 19,105 |
| `SteleBridge.Auto.erc20Deployment` | 15,087 | `_private.SteleBridgeAuto.Constructor.Source.0.SteleBridge.Creation.execution` | 17,458 |
| `_private.SteleBridgeAuto.Constructor.Source.0.SteleBridge.Creation.execution` | 14,729 | `SteleBridge.Creation.simulation` | 16,830 |

## Ten slowest declarations across all four workers

| M7-2 | µs | M7-2.5 | µs |
|---|---:|---|---:|
| `SteleBridge.Fixtures.vaultAgrees._proof_1_7` | 14,797,471 | `SteleBridge.Fixtures.erc20Runtime._proof_1` | 6,050,792 |
| `SteleBridge.Auto.erc20Image._proof_1` | 9,249,821 | `Sonatina.Checks.Spill.State.stored._proof_1_1` | 2,596,927 |
| `SteleBridge.Fixtures.erc20Code._proof_1` | 9,170,285 | `Sonatina.Checks.Spill.State.twoRounds._proof_1_1` | 2,375,962 |
| `SteleBridge.Fixtures.spinAgrees._proof_1_1` | 5,126,499 | `_private.Backend.Evm.Checks.Spill.0.Sonatina.Checks.Spill.policyCosts._proof_1_1` | 2,341,451 |
| `_private.SteleBridgeAuto.Constructors.0.SteleBridge.Auto.Tiny.scaleHash._proof_1_1` | 5,029,909 | `_private.Backend.Evm.Checks.Spill.0.Sonatina.Checks.Spill.capturedCosts._proof_1_1` | 2,276,836 |
| `SteleBridge.Extended.test_selector._proof_1_4` | 4,939,932 | `SteleBridge.Extended.image._proof_1` | 2,172,007 |
| `_private.SteleBridgeAuto.Constructors.0.SteleBridge.Auto.Tiny.ownerHash._proof_1_1` | 4,765,061 | `SteleBridge.Auto.tinyImmutableImage._proof_1` | 1,876,240 |
| `SteleBridge.gSelector._proof_1_26` | 4,750,927 | `_private.SonatinaExamples.Checks.Erc20.0.Sonatina.Examples.Erc20.Checks.executions._proof_1_1` | 1,862,158 |
| `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.totalSupplySelector._proof_1_1` | 4,740,661 | `SteleBridge.Fixtures.vaultCode._proof_1` | 1,834,556 |
| `_private.SteleBridge.ERC20.0.SteleBridge.Fixtures.transferSelector._proof_1_1` | 4,726,748 | `Sonatina.Checks.Spill.flatCosts._proof_1_1` | 1,779,380 |
