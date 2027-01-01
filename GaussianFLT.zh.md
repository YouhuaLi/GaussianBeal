# 高斯整数上的费马大定理

**定理**　设 $n\ge 3$ 为整数，$x,y,z\in\mathbb Z[i]$。若

$$
x^n+y^n=z^n,
$$

则 $x=0$、$y=0$ 或 $z=0$。

定理允许合数指数，也允许底数为单位或具有公因子。证明使用高斯整数上 Beal 方程的本原解分类。分类定理要求三个底数均为非零非单位，因此需要单独排除单位情形。

## 证明

记高斯整数的范数为

$$
N(s+ti)=s^2+t^2=|s+ti|^2.
$$

范数满足 $N(ab)=N(a)N(b)$。非零高斯整数的范数是正整数，范数为 1 的元素恰好是四个单位 $\pm1,\pm i$。

### 第一步　约化到本原解

反设 $xyz\ne 0$。由于 $\mathbb Z[i]$ 是欧几里得整环，取三个底数的最大公因子 $d$，写成

$$
x=da,\qquad y=db,\qquad z=dc.
$$

由 $d\ne 0$，在原方程中约去 $d^n$，得到

$$
a^n+b^n=c^n,\qquad abc\ne 0,\qquad \gcd(a,b,c)=1.
$$

最大公因子在相差一个单位的意义下唯一。这里 $\gcd(a,b,c)=1$ 表示没有高斯素数同时整除 $a,b,c$。

### 第二步　排除单位底数

假设 $a,b,c$ 中至少有一个是单位。若 $c$ 是单位，考虑 $a^n+b^n=c^n$。若 $a$ 或 $b$ 是单位，分别考虑 $c^n-b^n=a^n$ 或 $c^n-a^n=b^n$。

三种情形都能写成

$$
u^n\pm v^n=\varepsilon,
\qquad u,v\in\mathbb Z[i]\setminus\{0\},
\qquad |\varepsilon|=1.
$$

令 $A=N(u)$、$B=N(v)$。由反三角不等式，

$$
\left|A^{n/2}-B^{n/2}\right|
=\bigl\lvert |u|^n-|v|^n\bigr\rvert
\le |u^n\pm v^n|=1.
$$

若 $A\ne B$，不妨设 $A>B$。由于 $A,B$ 是正整数，$A\ge B+1$ 且 $B\ge1$。函数 $t\mapsto t^{n/2}$ 在正半轴上严格凸，故长度为 1 的区间上的增量随起点增加而增加。因此

$$
\begin{aligned}
A^{n/2}-B^{n/2}
&\ge (B+1)^{n/2}-B^{n/2}\\
&\ge 2^{n/2}-1\\
&\ge 2^{3/2}-1>1,
\end{aligned}
$$

矛盾。于是 **$N(u)=N(v)$**。

现在利用高斯整数的奇偶性。因为 $1+i$ 的范数为 2，

$$
\mathbb Z[i]/(1+i)\cong\mathbb F_2.
$$

在这个商环中 $i\equiv1$，故 $s+ti$ 的像为 $s+t\equiv s^2+t^2\pmod 2$，恰好由范数的奇偶性决定。由 $N(u)=N(v)$ 得

$$
u\equiv v\pmod{1+i}.
$$

由于商环的特征为 2，加号与减号给出同一结果，故

$$
u^n\pm v^n\equiv0\pmod{1+i}.
$$

这与 $u^n\pm v^n=\varepsilon$ 为单位矛盾。于是 $a,b,c$ 都不是单位。

### 第三步　应用高斯整数上的 Beal 分类定理

根据本仓库的[本原解分类定理](HeleniusEndToEnd.lean#L10)，若三个底数均为非零非单位、没有共同高斯素因子，且三个指数都至少为 3，则所有解均来自 Helenius 等式

$$
(-2+i)^3+(-2-i)^3=(1+i)^4=-4.
$$

特别地，指数三元组只能是

$$
(3,3,4),\qquad(3,4,3),\qquad(4,3,3).
$$

第一步得到的本原解满足分类定理的全部条件，但其指数三元组为 $(n,n,n)$。这将迫使 $n$ 同时等于 3 和 4，矛盾。因此

$$
\boxed{x^n+y^n=z^n,\quad n\ge3\quad\Longrightarrow\quad xyz=0.}
$$

证毕。

## 推论　高斯有理数域

同一结论在 $\mathbb Q(i)$ 上成立。若存在三个非零高斯有理数满足方程，取它们的非零公分母 $D\in\mathbb Z[i]$，则

$$
(Dx)^n+(Dy)^n=(Dz)^n
$$

给出一个三个底数均非零的高斯整数解，矛盾。

## Lean 如何验证单位情形

[GaussianFLT.lean](GaussianFLT.lean) 形式化了上述高斯整数定理。为避免在 Lean 中处理分数次幂，第二步采用如下整数估计。

设 $U+V=\varepsilon$ 为单位，$N(U)=A^n$，$N(V)=B^n$。这里 $U,V$ 可取带符号的幂。若 $1\le A<B$，令 $t=A^{n-1}$。由于 $n\ge3$，有 $N(U\bar\varepsilon)=A^n\le t^2$，从而 $|\operatorname{Re}(U\bar\varepsilon)|\le t$。因此

$$
\begin{aligned}
B^n=N(V)
&=N(\varepsilon-U)\\
&=1+N(U)-2\operatorname{Re}(U\bar\varepsilon)\\
&\le 1+A^n+2A^{n-1}.
\end{aligned}
$$

另一方面，保留三个因子并展开，得到

$$
\begin{aligned}
B^n
&\ge (A+1)^3 A^{n-3}\\
&= A^n+3A^{n-1}+3A^{n-2}+A^{n-3}\\
&> A^n+2A^{n-1}+1.
\end{aligned}
$$

两式矛盾。交换 $U,V$ 同样排除 $B<A$。当 $A=B$ 时，范数恒等式 $N(U+V)\equiv N(U)+N(V)\pmod 2$ 直接给出 $N(U+V)$ 为偶数，与 $N(\varepsilon)=1$ 矛盾。

## 复核与调用

在仓库根目录运行以下命令。首次构建需要先按[项目说明](README.zh.md)准备 Lean 和依赖。

```sh
lake build GaussianFLT
LEAN_NUM_THREADS=1 lake env leanchecker --verbose GaussianFLT
```

在其他 Lean 文件中可直接导入并检查定理。

```lean
import GaussianFLT

example (x y z : GaussianInt) (n : ℕ) (hn : 3 ≤ n)
    (h : x ^ n + y ^ n = z ^ n) : x = 0 ∨ y = 0 ∨ z = 0 :=
  Gaussian_FermatLastTheorem x y z n hn h

#check GaussianFLT.fermatLastTheoremWith
#check GaussianFLT.fractionField
#print axioms Gaussian_FermatLastTheorem
#print axioms GaussianFLT.fractionField
```

`GaussianFLT.fermatLastTheoremWith` 给出 Mathlib 标准形式 `FermatLastTheoremWith GaussianInt n`。`GaussianFLT.fractionField` 通过清分母证明了高斯有理数域 $\mathbb Q(i)$ 上的推论，其中 $\mathbb Q(i)$ 用 `FractionRing GaussianInt` 表示。
