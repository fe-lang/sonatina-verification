---
name: audit-battery
description: >-
  Orchestrates the 5-agent adversarial audit battery for Sonatina v2 across FV trust boundaries,
  Aberlé–Rouvoet PL fidelity, architecture/dead-code closure, EVM/Fe compiler engineering, and
  CI/audit tooling. Use when running the AUDIT.md Stage A5.3 exit gate or conducting a full
  adversarial milestone audit.
---

# Adversarial 5-Agent Audit Battery

Run five independent, read-only adversarial auditors in parallel against a clean `HEAD`, firsthand-verify every P0/P1 finding in source, and render a strict Pass/Fail gate verdict.

## Custom Subagents

Each auditor is defined as a dedicated read-only subagent under `.agents/agents/`:

1. [`audit-fv-trust`](../../agents/audit-fv-trust.md) — Formal Verification & Trust-Boundary Auditor (EF FV lens)
2. [`audit-pl-theory`](../../agents/audit-pl-theory.md) — PL & Dependent Type Theory Auditor (Aberlé–Rouvoet fidelity)
3. [`audit-architecture`](../../agents/audit-architecture.md) — Architecture, Dead-Code, & Doc-vs-Reality Consistency Auditor
4. [`audit-evm-compiler`](../../agents/audit-evm-compiler.md) — EVM & Fe Production Compiler Engineer Auditor
5. [`audit-ci-tooling`](../../agents/audit-ci-tooling.md) — Verification Engineering, CI/Audit Tooling, & TCB Maintainability Auditor

## Steps

1. **Confirm target state.** Run `git status --short && git rev-parse --short HEAD` to confirm the exact commit being audited (and list any uncommitted files to exclude, if applicable).
2. **Launch all 5 auditors in parallel.** Call `invoke_subagent` five times in a single turn with `TypeName` set to each agent name above (`audit-fv-trust`, `audit-pl-theory`, `audit-architecture`, `audit-evm-compiler`, `audit-ci-tooling`), passing the target commit hash and any explicit exclusion instructions. Keep all five strictly independent (no shared history or cross-talk during inspection). Wait for all five to return their file:line-cited reports.
3. **Firsthand coordinator verification.** Before accepting any finding:
   - Open and verify every reported **P0** and **P1** citation directly in the referenced files.
   - Re-verify any reported `scripts/audit.py` or meta-checker bypasses directly.
   - Check the repository's mechanical gates (`python3 scripts/audit.py`, `python3 scripts/test_audit.py` if present, `lake env lean scripts/check_axioms.lean` if present, and `python3 scripts/guarded_build.py --wfail`).
4. **Synthesize & evaluate exit gate.**
   - Deduplicate cross-cutting findings across the five reports and rank all confirmed issues (`P0`, `P1`, `P2`) with verified `file:line` citations.
   - **PASS:** `0 P0` findings and `0 unresolved P1` findings across all five auditors, with all mechanical gates green. (Clears `AUDIT.md` Stage `A5.3` so `AUDIT.md` may be retired.)
   - **FAIL:** Any confirmed P0 finding or unresolved P1 finding blocks sign-off and re-opens remediation in `AUDIT.md`.
