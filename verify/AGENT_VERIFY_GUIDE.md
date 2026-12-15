# Independent Verification Guide — Artin Primitive Roots in Sparse Prime Pools (`v2.0.0`)

## Option A: Core Pure-Mathlib Theorem (`Artin.sparse_pools`, 32.7 MB bundle)

Download `ArtinSparsePools-4.36.0.zip` (`v1.0.0` or inside `ArtinFullWindow-4.36.0.zip`), unzip, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`):

```bash
python -I -B verify.py --bin /path/to/lean-4.36.0/bin
```
Expected: `artin-export.jsonl` (SHA-256 `8c1a03f311983fc8c2b9a156856be03fabb5e1395763b5dc11dc6491bddaa468`, 25,508 theorem entries), target `Artin.sparse_pools`, axioms `{Classical.choice, Quot.sound, propext}`, `Lean default kernel accepts the solution`.

## Option B: Full Short-Window Corollary (`Artin.short_window`, `v2.0.0` 725.03 MB bundle)

Download `ArtinFullWindow-4.36.0.zip` (725.03 MB, binary-free, SHA-256 `60e5b09019c0c96727c653330f8875ee2c4da11c8b5a2c756f7ed75382173f50`), unzip on a ZIP64-capable filesystem (~5 GB free space for `window/artin-window.jsonl`), and run:

```bash
python -I -B window/verify_window.py --inspect-only
python -I -B window/verify_window.py --bin /path/to/lean-4.36.0/bin
```
Expected: `window/artin-window.jsonl` (4,549,066,375 bytes, 178,352 theorem entries, SHA-256 `bd29e8fdfe26b6b2a2cdf60e1363020264162b38023882128b1e5850ff44fce9`), target `Artin.short_window`, axioms strictly `{Classical.choice, Quot.sound, propext}`, `Lean default kernel accepts the solution`.

*Honest dependency note: `Artin.sparse_pools` is 100% pure Mathlib. `Artin.short_window` closes the short-interval AP distribution step in Lean using community-formalized `lsernau/grh-lean` (`LFunction_eq_zero_re`) and Goldbach `GrhProgressionError` (alongside the explicit conditional reduction `Artin.short_window_of_ap`), whereas the accompanying paper derives Corollary 2 via Timofeev's unconditional short-interval theorem.*
