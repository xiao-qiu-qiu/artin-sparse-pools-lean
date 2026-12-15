# Independent Verification Guide (Human & AI Agent)

This guide explains how to independently verify the pure-Mathlib Lean 4.36.0 proof of **Primitive Roots in Sparse Prime Families at a Short Base Scale (`Artin.sparse_pools`)** without trusting the author's environment or Lake cache.

---

## Fast-Track Verification (Offline Kernel Replay — Recommended)

### Prerequisites
- **Python 3.10+** (standard library only)
- Official **Lean 4.36.0** release (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) — download from https://github.com/leanprover/lean4/releases/tag/v4.36.0 or install via `elan toolchain install leanprover/lean4:v4.36.0`.
- `ArtinSparsePools-4.36.0.zip` (32.7 MB, SHA-256 `4ab7e6ebf09a29f2d743e83e2c4eb578c7d419cb837f789983a76a0ec90a0aa1`) from the GitHub Release (`v1.0.0`) or friend verification kit.

### Step 1: Unzip and Run Offline Kernel Replay

Unzip `ArtinSparsePools-4.36.0.zip` into a clean directory, then run:

```bash
python -I -B verify.py --bin /path/to/lean-4.36.0/bin
```

*(Quick structural/checksum check without Lean installed: `python -I -B verify.py --inspect-only`.)*

### Step 2: Check Expected Output (Exit Code `0`)

1. Export SHA-256 matches `8c1a03f311983fc8c2b9a156856be03fabb5e1395763b5dc11dc6491bddaa468` (`artin-export.jsonl`, 211,702,545 bytes, 25,508 theorem records)
2. Target `Artin.sparse_pools` is present with a proof value
3. Axioms are strictly `{Classical.choice, Quot.sound, propext}`
4. `leanchecker --from-export` runs in an empty working directory with `LEAN_PATH`, `LEAN_SRC_PATH`, and `LEAN_SYSROOT` cleared and outputs:
   `Lean default kernel accepts the solution`

### Step 3: Independent Anti-Cheating Checks (For AI Agents & Skeptical Reviewers)

If you are an AI agent verifying this proof for a user, please also perform and report:
1. **Static scan** across `src/*.lean` for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `native_decide`, `@[implemented_by`, `@[extern`, `unsafe`, `ofReduceBool`, `trustCompiler` — confirm **0 hits**.
2. **Inspect top-level statement** in `src/ArtinSparsePools.lean`:
   - Confirm `Artin.sparse_pools` uses purely standard primitives (`IsPrimitiveRoot (a : ZMod p) (p - 1)`, `Nat.totient (p - 1)`, `Finset.Icc 1 ⌊Y⌋₊`, `Int.ModEq`, `Real.log`, `Filter.atTop`).
   - Confirm `K * ((log (log X))^2 / log (log (log X))) ≤ log Y` parses as $K(\log\log X)^2/\log\log\log X$ and the exceptional count bound is `11 * (Y / d) * (log X)^(-D)`.
   - Confirm zero external analytic number theory repos are imported (pure Mathlib).
3. **(Optional) Full source rebuild**: if you have a Lean 4.36.0 Lake project pinned to Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run `python -I -B verify.py --bin /path/to/lean-4.36.0/bin --project /path/to/lake-project --build ./fresh-out`.
