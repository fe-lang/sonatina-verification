# AGENTS.md

Read [ROADMAP.md](ROADMAP.md) first on every session for the current baseline and open decisions.

## Boundaries & Enforcement

- `Prelude` is independent and self-sufficient (`Init` only), and is **not frozen** while foundations are under active design.
- Compiler libraries stay computable and zero-axiom in `Type`; only an outer soundness bridge (`EvmBridge`) referencing Mathlib-backed `EVMLean`/`EquiVM` may use `noncomputable` and classical `Prop`.
- Axiom ceilings, banned primitives, import walls, build-flag rules, and test-coverage rules are enforced canonically by [scripts/verify.py](scripts/verify.py) and [scripts/check_axioms.lean](scripts/check_axioms.lean) — do not duplicate them in prose.

## Lean 4.29 Pitfalls & Diagnosis

- **Banned anti-patterns:** `kernel_rfl`/`kernel_exact`, `WellFounded.fix`, unary `DecEq Nat` on 256-bit keys (`PMap.set`), and left-nested bind chains.
- **Structural recursion & implicit `propext` traps:** Failed structural recursion falls back to `WellFounded.fix` (`_unary`, `[propext, Quot.sound]`); bind varying indices before `:` or split nested `List` recursion with `mutual` and check with `termination_by structural x => x`. Avoid wildcard match leaks (`set_option backward.match.sparseCases false` when needed on large ASTs), `xs[i]?` (use total/explicit indexing helpers), `s!"..."` (use inductive errors), `OfNat (Fin n)` literals (use `Fin.mk`), and Mathlib `2 ^ 256` (use `wordMod`).
- **Measured `Init` lemma axioms (Lean 4.29):**
  - *`propext`:* `List.{append_assoc,append_nil,length_append,length_map,map_append,mem_cons,mem_append,nodup_cons}`, `Nat.{succ_ne_zero,add_sub_cancel,sub_add_cancel,add_mul,pow_one,pow_mul,mod_eq_of_lt,div_add_mod}`, `Bool.and_eq_true`.
  - *`propext` + `Quot.sound`:* `List.{all_eq_true,mem_map,nodup_append,mapM_cons}`.
  - *Axiom-free:* `Nat.{le_trans,lt_of_lt_of_le,add_lt_add_left,succ_le_succ,mod_lt,mul_add,pow_succ,not_le_of_gt,zero_mod}`, `if_pos`, `if_neg`.
- **Budgets & diagnosis:** Target `<600` LOC modules (hard cap `800`) and `<50` LOC lemmas; split `Spec`/`Impl`/`Proof`/`Checks`; zero `sorry` before handoff; rebuild/redesign rather than papering over memory or elaborator blowups. Diagnose leaks and elaboration bottlenecks with `#print axioms`, `#print` (for `_unary`), `set_option diagnostics true in #check <decl>`, and `set_option trace.Compiler.saveMono true` when checking runtime erasure of `Type`-valued witnesses.

## Verification & Pre-Commit Review

- Use `scripts/wt.sh new <slug>` for concurrent worktrees (never run `lake update` inside worktrees). Always run mechanical checks via `scripts/verify.py` before review:
  ```sh
  python3 scripts/verify.py --fast             # <2s: git hygiene, lakefile, elaborator-flag checks
  python3 scripts/verify.py --file PATH.lean   # fast checks + lake lean PATH (strict repo flags)
  python3 scripts/verify.py                    # full gate: fast + lake build + check_axioms + leanchecker
  ```
- **Scratch probes:** Compile out-of-tree experiments with:
  ```sh
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    --root=/path/to/scratch -o /path/to/scratch/out/Probe.olean /path/to/scratch/Probe.lean
  ```
- **Design forks:** Fix positive + adversarial negative controls before coding; test competing designs in isolated parallel scratch probes; report honestly what survives (including `"nothing"`), each design's first unjustified step, and any sideways discovery.
- **Pre-commit review (route around the claimant):** After `scripts/verify.py` passes on any non-trivial commit, run blind read-only review given **only** the diff, relevant interfaces, and acceptance goal (never author rationales), scoping reviewers strictly to what changed:
  - *Public types / specs / soundness theorems:* fresh reviewer reading **only exported Lean signatures** (no proofs or docstrings) to state literally what the types prove and probe for vacuity or uninstantiable hypotheses.
  - *IR / verification architecture:* probe compositional integrity and framing for the first unjustified step or hidden bypass.
  - *Executable compiler / codegen / tooling:* probe asymptotics, runtime proof erasure, scaling, target edge cases, or audit blind spots.
- **Closure:** Verify every cited `file:line` firsthand, report findings unfiltered, and stop once a pass finds nothing new (hand irreducible design or TCB uncertainty to the user). At milestone seams, verify fresh end-to-end composition and run a statement-only check of the full source-to-target theorem chain.
- **Audit & loop discipline:** Never claim an audit or cleanup is complete without verifying every claim mechanically against disk state (and stating what was checked), and never skip the pre-commit review gate. If repeated passes expose symptoms of the same upstream premise or broken design, stop patching and escalate the root decision.

## Git & Documentation Hygiene

- Keep at most one markdown document per area of concern, with **every rule or fact in one canonical home** where an agent naturally reads it before touching that area (zero cross-file redundancy).
- Describe exact `HEAD` reality in present tense and mark planned work explicitly; cite papers by authors, title, venue, and year (never `resources/`).
- Keep primary-literature references strictly separate from Sonatina's own synthesis and Lean encodings; verify author names, notation, and theorem numbers directly from source texts rather than memory.
- Never stage `.DS_Store`, `resources/`, or `.claude/settings.local.json`; never commit on `main` or push unless asked.
