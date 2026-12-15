# Primitive Roots in Sparse Prime Families at a Short Base Scale (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (8 pages)](paper/artin_sparse_pools_paper.pdf) · [中文译本 PDF (4 pages)](paper/artin_sparse_pools_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional, **pure-Mathlib Lean 4.36.0** formalization and self-contained manuscript establishing an average Artin primitive-root theorem over **arbitrary sparse prime pools** $|\mathcal{P}| \ge X^\delta$ in $(X, 2X]$, at the ultra-short base scale $\log Y \ge K (\log\log X)^2 / \log\log\log X$, with bases optionally restricted to any arithmetic progression of polylogarithmic modulus $d \le (\log X)^C$.

---

## Main Result

Write $L = \log X$, $\ell = \log L$, $m = \log \ell$, and $V = \ell^2 / m$.

**Theorem 1 (`Artin.sparse_pools`, Lean-verified).** Fix $D \ge 1$, $C \ge 0$, and $0 < \delta < 1$, and set $K = 1 + 100{,}000(C + 2D)/\delta$. For all sufficiently large $X$, every real $Y$ with $\exp(KV) \le Y \le X/2$, every prime set $\mathcal{P} \subset (X, 2X]$ with $|\mathcal{P}| \ge X^\delta$, every positive integer $d \le L^C$, and every integer $c$, the number of bases $1 \le a \le Y$ with $a \equiv c \pmod d$ satisfying

$$
\left| \sum_{p \in \mathcal{P}} \mathbf{1}_{\{a \bmod p \text{ is a primitive root}\}} - \sum_{p \in \mathcal{P}} \frac{\varphi(p-1)}{p-1} \right| > |\mathcal{P}| L^{-D}
$$

is at most $11\,(Y/d)\,L^{-D}$.

### Key Highlights vs. Prior Literature

- **Arbitrary sparse prime pools** ($|\mathcal{P}| \ge X^\delta$): unlike Klurman–Shparlinski–Teräväinen (BLMS 2025, Theorem 1.1), which handles all primes in an initial segment $[1, X]$, Theorem 1 applies to any preselected sparse subset of primes in $(X, 2X]$ without any divisor-size assumption on $p-1$, centered at the exact pool density $\sum_{p \in \mathcal{P}} \varphi(p-1)/(p-1)$.
- **Self-contained smooth/rough base retention**: avoids directly substituting KST's (3.1) into (1.6) at modulus limit $X^2$ (where the printed exponent would degrade to $\ell^2$ rather than $\ell^2/m$), instead discarding a tiny base subset upfront via Rankin's trick and applying the primitive multiplicative large sieve on the rough part.
- **Zero external analytic number theory repos**: formalized in just **17 modules** purely over standard Mathlib (zero Siegel theorem, zero external repositories).
- **Corollary 2 (`Artin.short_window`, formalized in `v2.0.0`)**: on complete short prime windows $(X, X+H]$ with $H \ge X^{7/12+\varepsilon}$, replaces the exact pool center by $\mathcal{A}\pi_I$. In Lean 4.36.0 this is formalized both as an explicit conditional reduction (`Artin.short_window_of_ap`, 9 modules) and as a fully closed theorem (`Artin.short_window`, 178,352 exported theorem entries in `ArtinFullWindow-4.36.0.zip`) using community-formalized `lsernau/grh-lean` (`LFunction_eq_zero_re`) and Goldbach `GrhProgressionError` (distinct from the paper's unconditional Timofeev route).

---

## Formal Statement (Zero Custom Wrappers)

In [`lean/src/ArtinSparsePools.lean`](lean/src/ArtinSparsePools.lean), the single top-level theorem `Artin.sparse_pools` is stated purely in standard Lean 4 and Mathlib primitives (`IsPrimitiveRoot`, `ZMod`, `Nat.totient`, `Finset.Icc`, `Int.ModEq`, `Real.log`, `Filter.atTop`):

```lean
theorem sparse_pools (D C δ : ℝ) (hD : 1 ≤ D) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Y : ℝ, 0 < Y →
        K * ((log (log X))^2 / log (log (log X))) ≤ log Y → Y ≤ X / 2 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X < p ∧ (p : ℝ) ≤ 2 * X) →
        X^δ ≤ (P.card : ℝ) →
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (log X)^C → ∀ c : ℤ,
        ((((Icc 1 ⌊Y⌋₊).filter fun a : ℕ => (a : ℤ) ≡ c [ZMOD (d : ℤ)]).filter fun a : ℕ =>
          (P.card : ℝ) * (log X)^(-D) <
            |(∑ p ∈ P, if IsPrimitiveRoot (a : ZMod p) (p - 1) then (1 : ℝ) else 0) -
              ∑ p ∈ P, (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)|).card : ℝ) ≤
          11 * (Y / d) * (log X)^(-D)
```

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download `ArtinSparsePools-4.36.0.zip` (32.7 MB) from the **GitHub Release (`v1.0.0`)** assets, unzip it, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -I -B verify.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- Export SHA-256 `8c1a03f311983fc8c2b9a156856be03fabb5e1395763b5dc11dc6491bddaa468` (`artin-export.jsonl`, 211,702,545 bytes, 25,508 theorem records)
- Target `Artin.sparse_pools` present with proof term; axioms strictly `{propext, Classical.choice, Quot.sound}`
- `Lean default kernel accepts the solution`

See [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md) for complete verification instructions (including AI-agent audit checklist).

---

## Verification Summary & Honest Boundaries

- **Proof corpus**: 17 pure-Mathlib modules, 119 declarations, 107 theorems; zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero external repositories.
- **Scope boundary (`v2.0.0`)**: Theorem 1 (`Artin.sparse_pools`) is 100% pure Mathlib (17 modules, `ArtinSparsePools-4.36.0.zip`). Corollary 2 (`Artin.short_window`) is now also verified in Lean 4.36.0 (`ArtinFullWindow-4.36.0.zip`, 725.03 MB, binary-free, SHA-256 `60e5b09019c0c96727c653330f8875ee2c4da11c8b5a2c756f7ed75382173f50`, 178,352 theorem records, standard 3 axioms), using community `lsernau/grh-lean` (`LFunction_eq_zero_re`) + Goldbach `GrhProgressionError` (plus explicit reduction `Artin.short_window_of_ap`), whereas the paper manuscript uses Timofeev's unconditional short-interval theorem.
- **Exceptional bases**: The exceptional base set may depend on the chosen prime pool $\mathcal{P}$; no fixed-base assertion is made.

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical proof and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex) purely over Mathlib. **Gemini 4 Neon** (via Antigravity) assisted with independent top-level statement/axiom auditing, verification-kit packaging, manuscript editing, the Chinese edition, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.

**Upstream Acknowledgements:** **Lean 4.36.0** and **Mathlib** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
