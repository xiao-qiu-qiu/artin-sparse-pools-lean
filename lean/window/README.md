# 完整素数短窗

[Artin.short_window](ArtinFullWindow.lean) 取实数 $D\ge1$、$C\ge0$、$\varepsilon>0$。记 $L=\log X$、$\ell=\log L$、$m=\log\ell$。对充分大 $X$，取 $X^{7/12+\varepsilon}\le H\le X$ 和 $0<Y\le X/2$，要求 $\log Y\ge K\ell^2/m$。令 $P$ 为 $(X,X+H]$ 的全体素数。每个模 $d\le L^C$ 的剩余类中，偏差严格超过 $|P|L^{-D}$ 的正整数底数至多 $11(Y/d)L^{-D}$ 个。中心是

$$|P|\mathcal A,\qquad \mathcal A=\prod_{p\ {\rm prime}}\left(1-\frac1{p(p-1)}\right).$$

`primeWindow_mem` 核对开闭端点，`artinConstant_eq_tsum` 将 Euler 乘积与绝对收敛级数对应起来。

## 分布输入与证明

原稿 `ArtinWindowInput.tex` 使用 Timofeev 的短区间分布估计。这里使用上游 `Main` 模块中对全部 Dirichlet 字符成立的 `LFunction_eq_zero_re`，由 `Conjectures.Goldbach.GrhProgressionError` 推出逐模 $\psi$ 误差。`ArtinPrimeAP` 去掉真素幂并作分部求和，把区间素数计数与 $\sum_{X<n\le X+H}1/\log n$ 除以 $\varphi(q)$ 比较。

`ArtinDivisor` 对 $\varphi(p-1)/(p-1)$ 作 Möbius 反演，处理所有 $q\le\lfloor X+H\rfloor$。权重 $|\mu(q)|/q$ 使误差相加只损失一个对数。`ArtinTail` 将剩余级数压到 $8/\sqrt{\lfloor X+H\rfloor}$。`ArtinCenter` 得到 $O(\sqrt X\log^3 X)$ 的合计误差。`ArtinWindowScale` 利用 $7/12-1/2=1/12$ 的余量。最后 `ArtinWindow` 将中心误差和核心定理各取 $D+1$，合成所需精度。

## 来源

- `vendor/grh` 使用 Levent Alpöge 与 Claude 的 `grh_show_term` 可读版，本地 `Migrated/lsernau/grh-lean/grh_show_term`，保留 `LICENSE`、`NOTICE`、`ATTRIBUTION.md`、原说明和版本锁。
- `vendor/Conjectures/Goldbach/GrhProgressionError.lean` 与 `ArtinPrimeAP.lean` 所据的 `Cai2002ChenTheoremSmallPrimes19over20/GrhPrimeAP.lean` 来自 Open Conjecture Platform 的 Goldbach 社区证明，锁版 `71fa2af495226b35f33b55969253c04cbe5df5e5`，Apache 2.0。摘编范围与调整见 `ArtinPrimeAP.lean` 文件头。
- 本题使用 Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，与核心包相同。

## 复验

在完整包根目录运行，脚本需要 Python 3.11 或更新版本。`--bin` 指向 Lean 4.36.0 的 `bin` 目录。离线回放只读取导出文件及其摘要，运行于临时空目录，清除 Lean 搜索路径。

完整包的 `window/build.tsv` 按包根目录相对路径列出 12 个短窗模块和 804 个上游模块的源码及本次 `.olean` 的 SHA-256。核心源码摘要见包根目录的 `build.log`。

```powershell
python -I -B window/verify_window.py --inspect-only
python -I -B window/verify_window.py --bin <lean-bin>
python -I -B window/verify_window.py --bin <lean-bin> --project <lake-project> --build <new-directory>
```

源码复编需要已有的锁定 Mathlib 构建。`clean` 是稀素池核心，`grh436` 是分布输入，`window-clean` 是短窗模块。`--reduction-only` 检查到 `Artin.short_window_of_ap`，保留显式分布前提。完整复编会继续检查 `Artin.short_window`，执行 `leanexport` 和 `leanchecker --from-export`。在研究工作区，脚本默认由锁定的上游目录读取源码，指定 `--export` 可直接核查本次运行生成的 JSONL。
