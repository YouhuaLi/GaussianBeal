# 高斯整数上 Beal 方程本原解的完整分类

[English](README.md) · [中文论文](paper/proof.pdf) · [英文论文](paper/proof-en.pdf) · [Lean 主定理](HeleniusEndToEnd.lean#L10) · [证明来源](SOURCES.md)

设 $a,b,c\in\mathbb Z[i]$ 均非零、非单位，且没有共同的高斯素因子。对所有至少为 3 的整数指数，包括合数指数，方程 $a^x+b^y=c^z$ 恰有 **一个等价类，共 24 个有序六元组**。代表元为

$$
(-2+i)^3+(-2-i)^3=(1+i)^4=-4.
$$

[等价关系](src/GBOrbit.lean#L80) 由交换加数、立方移项时对底数取负、右侧四次根乘高斯单位这三种操作生成。[解表](audit/ordered-solutions.tsv) 中的 $(3,3,4)$、$(3,4,3)$ 和 $(4,3,3)$ 各有 8 项。

## 高斯整数上的费马大定理

对任意整数 $n\ge 3$，若 $x,y,z$ 属于 $\mathbb Z[i]$ 或 $\mathbb Q(i)$，则

$$
x^n+y^n=z^n\quad\Longrightarrow\quad xyz=0.
$$

这个推论允许底数为单位，也无需假设互素。先约去最大公因子，再利用范数估计和模 $1+i$ 的奇偶性排除单位底数。剩下的本原解必须满足分类定理，但三个指数不可能同时相等。清除公分母即可将结论推广到 $\mathbb Q(i)$。

详见[中文证明](GaussianFLT.zh.md)和 [Lean 源码](GaussianFLT.lean)。可单独构建并回放该模块。

```sh
lake build GaussianFLT
LEAN_NUM_THREADS=1 lake env leanchecker --verbose GaussianFLT
```

## 在新克隆的仓库中复核

在 macOS 或 Linux 上安装 Git、Python 3.9 或以上版本及 [elan](https://github.com/leanprover/elan)，进入本仓库根目录后执行

```sh
./verify.sh --cache
```

首次运行需要联网安装 Lean、获取锁定的依赖和 Mathlib 缓存。脚本先检查分类定理的源码散列、导入关系、题面、区间及解表，然后编译分类定理和费马推论。脚本另启 Lean 进程核对分类定理的类型和六项公理报告，最后用 Lean 内核回放 `HeleniusEndToEnd`。可用上节命令单独回放 `GaussianFLT`。无需原研究目录、预编译的本项目文件或平台账户。

分类定理的源码清单共 **2,958 个证明模块**，含大量有限检验证书。默认构建还会编译独立的推论模块 `GaussianFLT`。全新构建可能需要很多小时，请预留充足内存和磁盘。脚本默认使用两个 Lake 工作线程，每个 Lean 编译进程使用一个线程。内存紧张时可用 `LEAN_NUM_THREADS=1 ./verify.sh`。中断后保留 `.lake/build`，直接运行 `./verify.sh` 续编。上游源码中的部分风格和弃用警告会原样显示。

| 命令 | 核验范围 |
| --- | --- |
| `./verify.sh --sources` | 仅用 Python 离线核对发布清单、题面、区间和 24 个解，不编译 Lean |
| `./verify.sh` | 源码检查、增量构建、类型及公理检查、最终模块回放 |
| `./verify.sh --review` | 用已经完成的构建重跑复查和回放。修改证明后应先重新构建 |

### 手动执行 Lean 各步骤

```sh
lake exe cache get
LEAN_NUM_THREADS=2 LEAN_IMPORT_WORKERS=1 lake build
lake env lean -j1 -s131072 -M10500 -DElab.async=false -DwarningAsError=true Review.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose HeleniusEndToEnd
```

[Review.lean](Review.lean) 用独立写出的命题检查主定理。每条公理报告都应恰含 `propext`、`Classical.choice`、`Quot.sound`。默认回放在既有导入环境中检查最终模块。若需将全部导入一并放入空环境回放，可在成功构建后另行运行 `LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose HeleniusEndToEnd`，耗时和内存开销会显著增加。

## 阅读入口

| 结论 | Lean 声明 |
| --- | --- |
| [完整分类](HeleniusEndToEnd.lean#L10) | `Conjectures.GaussianBeal.HeleniusUnique` |
| [唯一等价类](HeleniusEndToEnd.lean#L33) | `GaussianBeal.Final.oneOrbit` |
| [恰好 24 项](HeleniusEndToEnd.lean#L36) | `GaussianBeal.Final.exactCount` |
| [解表无重复且穷尽](HeleniusEndToEnd.lean#L39) | `GaussianBeal.Final.exactList` |
| [最后的 (3,4,5) 排除](src/Conjectures/GaussianBeal/KleinFull.lean) | `Conjectures.GaussianBeal.KleinFull` |
| [高斯整数上的费马大定理](GaussianFLT.lean#L101) | `Gaussian_FermatLastTheorem` |
| [高斯整数上的 Mathlib 标准表述](GaussianFLT.lean#L65) | `GaussianFLT.fermatLastTheoremWith` |
| [高斯有理数域上的费马大定理](GaussianFLT.lean#L107) | `GaussianFLT.fractionField` |

依次可看 [指数约化](src/GBReduction.lean)、[排序与移项](src/GBOrder.lean)、[39 个分题](src/GBSpec.lean)、[分支推导](src/GBBranches.lean)、[已证高度界](src/GBResources.lean) 和 [全局组装](src/GaussCases16_Full.lean)。论文解释全局证明和代表性分支，大篇幅的辅助证明与计算由 Lean 文件给出。两份论文的 [中文源码](paper/proof.tex) 和 [英文源码](paper/proof-en.tex) 均使用 XeLaTeX。

[绝对谱高度不等式详解](SpectralHeight.zh.md)以 $a^5+b^5=c^r$（$r\ge 5$）为例，推导范数上界 $N(c)^r<2^{152}$，并解释如何据此把候选解限制在有限范围内。

## 版本与自动检查

- 已锁定 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。复现该版本时保留 [lake-manifest.json](lake-manifest.json)。
- 源码散列对应本版快照。有意修改证明后，可直接执行上面的 Lean 命令。经审查后再更新发布清单。
- [GitHub Actions](.github/workflows/verify.yml) 在推送及拉取请求时自动运行离线检查。用 **Run workflow** 启动耗时较长的 Lean 验证。若构建超出本次时限，任务会明确报告未完成，并在缓存可用时保存构建进度。可在同一提交上重新运行，直到最终复查和回放成功。
- 上游署名与许可证见 [SOURCES.md](SOURCES.md) 和 [NOTICE](NOTICE)。
