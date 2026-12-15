# 短底数尺度下稀疏素数族上的平均本原根定理（Lean 4.36.0）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#验证摘要与诚实边界)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#验证摘要与诚实边界)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (7 页)](paper/artin_sparse_pools_paper.pdf) · [中文译本 PDF (4 页)](paper/artin_sparse_pools_paper_zh.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含一套**纯基于 Mathlib** 的无条件 **Lean 4.36.0** 形式化证明与自包含中英文论文：对 $(X, 2X]$ 内**任意**至少包含 $X^\delta$ 枚素数的稀疏素数池 $\mathcal{P}$，在极短底数尺度 $\log Y \ge K(\log\log X)^2 / \log\log\log X$ 下建立平均 Artin 本原根定理，并允许底数限制在多对数模 $d \le (\log X)^C$ 的任意同余类中。

---

## 核心定理

记 $L = \log X$、$\ell = \log L$、$m = \log\ell$、$V = \ell^2/m$。

**定理 1（`Artin.sparse_pools`，已完成 Lean 形式化）**：固定 $D\ge 1$、$C\ge 0$、$0<\delta<1$，显式取 $K = 1 + 100{,}000(C+2D)/\delta$。对一切充分大 $X$、任意 $\exp(KV) \le Y \le X/2$、任意素数池 $\mathcal{P}\subset(X,2X]$ 满足 $|\mathcal{P}|\ge X^\delta$、任意 $1\le d\le L^C$ 及任意整数 $c$，在满足 $1\le a\le Y$ 且 $a\equiv c\pmod d$ 的整数底数中，违背

$$
\left| \sum_{p\in\mathcal{P}} \mathbf{1}_{\{a\bmod p\text{ 为本原根}\}} - \sum_{p\in\mathcal{P}} \frac{\varphi(p-1)}{p-1} \right| \le |\mathcal{P}| L^{-D}
$$

的例外底数至多为 $11\,(Y/d)\,L^{-D}$ 个。

- **任意稀疏素池**：无需假设 $p-1$ 具有典型除数分布，以所选素池的精确密度和为中心。
- **绕开 KST 代入障碍**：通过光滑部/粗糙部分离与公共保留底数集 $G$ 直接证明极短尺度字符和估计，不将 KST (BLMS 2025) 作为黑箱。
- **纯 Mathlib 零外部库**：仅 17 个 Lean 模块，零外部解析数论仓库、零 Siegel 定理。

---

## 离线一键内核复验（无需 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载 `ArtinSparsePools-4.36.0.zip`（32.7 MB），解压后用官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -I -B verify.py --bin /path/to/lean-4.36.0/bin
```

成功标志：导出 SHA-256 为 `8c1a03f311983fc8c2b9a156856be03fabb5e1395763b5dc11dc6491bddaa468`，传递公理严格为 `{propext, Classical.choice, Quot.sound}`，输出 `Lean default kernel accepts the solution` 且退出码为 `0`。详细指南见 [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md)。

---

## 验证摘要与诚实边界

- **源码规模**：17 个纯 Mathlib 模块、119 条声明、107 条定理，零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`。
- **范围边界（`v1.0.0`）**：定理 1（`Artin.sparse_pools`）已完成全量 Lean 4.36.0 形式化；论文中的推论 2（在完整短窗 $H\ge X^{7/12+\varepsilon}$ 上利用 Timofeev 定理将中心替换为 Artin 常数 $\mathcal{A}\pi_I$）目前为论文级推论。例外底数集允许依赖所选素数池，不作固定底数主张。

---

## AI 贡献声明与致谢

> 本研究通过人机协作完成。核心数学证明与 Lean 4 形式化**主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成**，纯基于 Mathlib。**Gemini 4 Neon**（Antigravity）协助完成了顶层声明与公理审计、复验包封装、中英文论文修订与仓库整理。人类作者负责选题、工作流编排、独立复验与学术诚信审核，并对公开发布的成果承担责任。

感谢 **Lean 4.36.0** 与 **Mathlib**（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。


---

## `v2.0.0` 升级：完整短素窗推论（`Artin.short_window`）

- **`Artin.sparse_pools`**（核心定理，17 个模块）：仍保持 **100% 纯 Mathlib 无条件**，零外部仓库。
- **`Artin.short_window`**（短素窗推论，$H \ge X^{7/12+\varepsilon}$，中心替换为 $\mathcal{A}\pi_I$）：在 `v2.0.0` 中已完整形式化并通过空环境 `leanchecker --from-export` 验签（`window/artin-window.jsonl`，4,549,066,375 字节，178,352 条定理，传递公理严格为 `{Classical.choice, Quot.sound, propext}`）。
- **诚实依赖说明**：Lean 端短窗推论同时给出显式前提归约定理 `Artin.short_window_of_ap`（9 模块），以及调用社区形式化的 `lsernau/grh-lean`（`LFunction_eq_zero_re`）与 Goldbach `GrhProgressionError` 闭合的 `Artin.short_window`；这与论文正文使用无条件 Timofeev 短区间定理的证明路线不同。
- **跨平台完整核包**：`ArtinFullWindow-4.36.0.zip`（725.03 MB，零可执行文件，SHA-256 `60e5b09019c0c96727c653330f8875ee2c4da11c8b5a2c756f7ed75382173f50`），运行 `python -I -B window/verify_window.py --bin /path/to/lean-4.36.0/bin` 即可离线复验。
