import SteleBridge.ERC20

/-!
Compare the two runtimes in Cancun EVMLean from fresh, identical cold states.
The decimal byte array is data only. Run after building SteleBridge with
`lake env lean --run scripts/erc20_bench.lean`.
-/

set_option autoImplicit false

open Ethereum Ethereum.EVM ERC20

private def solcBytes : IO ByteArray := do
  let src ← IO.FS.readFile ".lake/packages/EquiVM/Examples/ERC20/Bytecode.lean"
  let [_,tail] := src.splitOn "def erc20Bytecode : ByteArray :=" |
    throw (IO.userError "missing or ambiguous solc runtime")
  let [_,data] := ((tail.splitOn "]⟩").headD "").splitOn "⟨#[" |
    throw (IO.userError "missing solc runtime bytes")
  let mut code := ByteArray.empty
  for token in data.splitOn "," do
    let some b := token.trimAscii.toString.toNat? |
      throw (IO.userError s!"unexpected token {token}")
    if b > 255 then throw (IO.userError "invalid solc byte")
    code := code.push b.toUInt8
  return code

private def balances (source dest allowance : Nat) : Account :=
  let a := Account.updateStorage default ⟨2⟩ ⟨100⟩
  let b := a.updateStorage (erc20BalanceOfSlot (.address 1)) (.ofNat source)
  let c := b.updateStorage (erc20BalanceOfSlot (.address 2)) (.ofNat dest)
  c.updateStorage (erc20AllowanceSlot (.address 1) (.address 3)) (.ofNat allowance)

private def initial := balances 100 0 40

private structure Trial where
  name : String
  selector : Nat
  caller : AccountAddress
  args : List Nat
  value : Nat
  expected : Option (Nat × Account)

private def trials : List Trial := [
  ⟨"totalSupply", 0x18160ddd, 1, [], 0, some (100, initial)⟩,
  ⟨"totalSupply payment", 0x18160ddd, 1, [], 1, none⟩,
  ⟨"balanceOf", 0x70a08231, 1, [1], 0, some (100, initial)⟩,
  ⟨"balanceOf payment", 0x70a08231, 1, [1], 1, none⟩,
  ⟨"allowance", 0xdd62ed3e, 1, [1,3], 0, some (40, initial)⟩,
  ⟨"allowance payment", 0xdd62ed3e, 1, [1,3], 1, none⟩,
  ⟨"approve", 0x095ea7b3, 1, [3,7], 0, some (1, balances 100 0 7)⟩,
  ⟨"approve payment", 0x095ea7b3, 1, [3,7], 1, none⟩,
  ⟨"transfer", 0xa9059cbb, 1, [2,7], 0, some (1, balances 93 7 40)⟩,
  ⟨"transfer balance", 0xa9059cbb, 1, [2,101], 0, none⟩,
  ⟨"transferFrom", 0x23b872dd, 3, [1,2,7], 0, some (1, balances 93 7 33)⟩,
  ⟨"transferFrom allowance", 0x23b872dd, 3, [1,2,41], 0, none⟩
]

private def peak (valid : Array UInt256) : Nat → State → Nat → IO Nat
  | 0, _, _ => throw (IO.userError "trace exhausted")
  | n+1, s, high => do
    let high := max high s.machineState.stack.length
    match Xstep valid s with
    | .ok (next, none) => peak valid n next high
    | .ok (next, some _) => pure (max high next.machineState.stack.length)
    | .error err => throw (IO.userError s!"trace raised {repr err}")

-- The runtime theorem observes neither event metadata nor revert payloads.
-- Check each implementation's convention separately for this comparison.
private def logsOK (solc : Bool) (changed : Bool) (logs : LogSeries) : Bool :=
  if changed then
    match logs.toList with
    | [event] =>
      if solc then event.topics.size == 3 && event.data == (UInt256.ofNat 7).toByteArray
      else event.topics.isEmpty && event.data.isEmpty
    | _ => false
  else logs.isEmpty

private def bench (solc : Bool) (t : Trial) (code : ByteArray) : IO (Nat × Nat) := do
  let data := Sonatina.beBytes 4 t.selector ++ t.args.flatMap (Sonatina.beBytes 32)
  let I : ExecutionEnv := { (default : ExecutionEnv) with
    codeOwner := 100, sender := t.caller, source := t.caller, calldata := ⟨data.toArray⟩,
    weiValue := .ofNat t.value, code, perm := true }
  let σ := (∅ : AccountMap).insert I.codeOwner initial
  let budget := UInt256.ofNat 100000
  let start := { (default : State) with
    accountMap := σ, σ₀ := σ, executionEnv := I, machineState.gasAvailable := .ofUInt256 budget }
  let high ← peak (D_J code 0) (budget.toNat + 1) start 0
  match Ξ σ σ budget default I, t.expected with
  | .ok (.success (σ', gas, sub) bytes), some (ret, final) =>
    unless bytes == (UInt256.ofNat ret).toByteArray &&
        (σ'.get? I.codeOwner).map (·.storage.toList) == some final.storage.toList &&
        logsOK solc (final.storage.toList != initial.storage.toList) sub.logSeries do
      throw (IO.userError s!"return data, storage or log mismatch ({t.name})")
    return (budget.toNat - gas.toNat, high)
  | .ok (.revert gas bytes), none =>
    unless bytes.isEmpty == (!solc || t.value != 0) do
      throw (IO.userError s!"unexpected revert payload ({t.name})")
    return (budget.toNat - gas.toNat, high)
  | .error err, _ => throw (IO.userError s!"Ξ raised {repr err} ({t.name})")
  | _, _ => throw (IO.userError s!"unexpected outcome ({t.name})")

def main : IO Unit := do
  let solc ← solcBytes
  let ours := EvmBridge.codeBytes SteleBridge.Fixtures.erc20Code
  IO.println s!"Runtime bytes: Sonatina {ours.size}, solc {solc.size}"
  IO.println "call | Sonatina gas | peak | solc gas | peak"
  for t in trials do
    let (g,p) ← bench false t ours
    let (g',p') ← bench true t solc
    IO.println s!"{t.name} | {g} | {p} | {g'} | {p'}"
