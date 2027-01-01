# OpenAI 的绝对谱高度不等式与高斯整数上的 Beal 方程

OpenAI 在 2026 年 12 月 14 日的预印本 [*Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) 中提出了**绝对谱高度不等式**（Absolute Spectral Height Inequality）。一般形式见原文第 7–9 页的定理 2.1。

在这个项目里，谱高度方法解决了一个关键困难。**假如高斯整数上的 Beal 方程有本原解，怎样证明它的底数和指数都不能任意大？**

以 $a^5+b^5=c^r$ 为例，证明从高次幂的素因子重数出发，得到三个幂的范数都小于 $2^{152}$。再结合唯一分解，当素数 $r\ge 7$ 时，一个关键辅助变量的实部和虚部绝对值都不超过 5。下文将逐步解释这两个数字的来历。

## 一、高斯整数上的分类问题

考虑方程

$$
a^x+b^y=c^z,\qquad a,b,c\in\mathbb Z[i],\qquad x,y,z\ge 3.
$$

要求三个底数非零、非单位，并且没有共同的高斯素因子。由于整除任意两个底数的素数也会整除第三个底数，这里的本原性等价于三个底数两两互素。

高斯整数上确实存在本原解。例如 Fred W. Helenius 发现的等式

$$
\boxed{(-2+i)^3+(-2-i)^3=(1+i)^4=-4.}
$$

因此，直接把正整数上的无解命题搬到高斯整数上会遇到反例。本项目的[主定理](HeleniusEndToEnd.lean#L10)证明，在上述条件下，**所有本原解恰好构成一个等价类，共有 24 个有序六元组**。

[等价变换](src/GBOrbit.lean#L80)包括交换加数、立方项移到等号另一边时对其底数取负，以及让右侧四次幂的底数乘高斯单位。四次幂有三个位置，两个立方底数有两种次序，四次根有四种选择，共 $3\times 2\times 4=24$ 项，详见[有序解表](audit/ordered-solutions.tsv)。

证明的困难在于，哪怕只研究 $a^5+b^5=c^r$，素数 $r$ 和三个底数也都没有先验上界。若能证明 $N(c)^r<2^{152}$，由于非零非单位的范数至少为 2，立刻就有

$$
2^r\le N(c)^r<2^{152},\qquad r<152.
$$

固定 $r$ 后，$c$ 也被限制在复平面上半径为 $2^{76/r}$ 的圆盘内。高度界由此同时限制了指数和底数。

## 二、什么是高度？

高度衡量代数数的算术复杂程度。对于既约分数 $t=a/b$，常用的对数高度为

$$
h(t)=\log\max(|a|,|b|).
$$

对高斯整数 $z=u+vi$，定义

$$
N(z)=z\bar z=u^2+v^2=|z|^2.
$$

若 $a,b\in\mathbb Z[i]$ 互素，通常的射影对数高度可以写成

$$
h([a:b])=\frac12\log\max\{N(a),N(b)\}.
$$

在论文采用的标准欧几里得度量下，相应的高度为

$$
h_2([a:b])=\frac12\log\bigl(N(a)+N(b)\bigr).
$$

两者之差介于 $0$ 和 $\frac12\log 2$ 之间。因此，在互素坐标下，证明高度有上界就能限制底数的大小。下文的 $\log$ 表示自然对数，$\log_2$ 表示以 2 为底的对数。

理解谱高度方法需要同时观察两种大小。

- **阿基米德大小**由通常的复绝对值 $|u+vi|=\sqrt{u^2+v^2}$ 给出。
- **非阿基米德大小**取决于素因子的重数。对于高斯素数 $\pi$ 和非零高斯整数 $a$，令 $\operatorname{ord}_\pi(a)=\max\{k:\pi^k\mid a\}$。

高次幂满足

$$
\operatorname{ord}_\pi(a^x)=x\operatorname{ord}_\pi(a).
$$

只要 $\pi\mid a$，就有 $\operatorname{ord}_\pi(a^x)\ge x$。谱高度方法利用的正是这种对每一个素因子都成立的高重数条件。

## 三、从 Beal 方程到射影直线上的逼近

令 $A=a^x$、$B=b^y$、$C=c^z$。由 $A+B=C$，构造

$$
t=\frac AC,\qquad 1-t=\frac BC.
$$

由于 $A,B,C$ 两两互素，分母不会抵消对应分子的素因子。于是得到下表。

| 高斯素数的位置 | 局部条件 | 对应的逼近目标 |
|---|---|---|
| $\pi\mid a$ | $\operatorname{ord}_\pi(t)\ge x$ | $0$ |
| $\pi\mid b$ | $\operatorname{ord}_\pi(1-t)\ge y$ | $1$ |
| $\pi\mid c$ | $\operatorname{ord}_\pi(1/t)\ge z$ | $\infty$ |

这里的接近按 $\pi$ 进绝对值衡量。逼近 $\infty$ 可以理解为倒数逼近 0。

这样，原方程就引出了一个丢番图逼近问题。**一个代数点能否在许多不同的有限素位上，以很高的阶数同时接近各自指定的目标点？**

这也解释了 ABC 猜想、广义费马方程和 Beal 方程为什么都与 $\mathbb P^1\setminus\{0,1,\infty\}$ 有关。为获得强到足以限制解大小的估计，实际证明还会引入辅助代数点、高阶局部信息和频率参数。

## 四、绝对谱高度不等式的内容

### 一般形式

设 $E/\mathbb Q$ 是有限伽罗瓦扩张，$v$ 遍历它的有限素位。选择行列式为 1 的实矩阵来规定无穷位度量。在下述稳定性条件下，[原论文定理 2.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)给出

$$
\boxed{
\sum_v n_v\bigl(G_v-w_vh(\alpha_v)\bigr)
\le
\int_0^\infty a(u)h(P(u))\frac{du}{u^2}
+\frac12\bigl(C_P(a)+D_P(a)\bigr).
}
$$

| 符号 | 含义 |
|---|---|
| $n_v$ | 若 $v$ 位于有理素数 $p$ 上方，则 $n_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]$ |
| $u$ | 正实数频率参数 |
| $P(u)$ | 随频率分段变化的射影代数点 |
| $a(u)$ | 非负整数值的测量阶数，分段常值且支集紧，这里的 $a$ 与方程底数无关 |
| $\alpha_v$ | 在素位 $v$ 处指定的有理目标点 |
| $w_v$ | 非负局部权重，只有有限多个非零 |
| $G_v$ | 合并各频率的局部贡献，并扣除共享输入造成的重叠 |
| $h$ | 选定无穷位度量后的绝对射影高度 |
| $C_P(a),D_P(a)$ | 描述频率相互作用的两个显式二次型 |

直观地说，所有有限素位上的逼近贡献之和，受到代数点的高度、目标点的加权高度和显式谱修正项的共同限制。

**稳定性条件**要求将 $a(u)\,du/u^2$ 平均分配给 $P(u)$ 的各个伽罗瓦共轭，再把权重 $n_vw_v$ 加给目标点 $\alpha_v$。任何单个射影点获得的总权重都不能超过全部权重的一半。原论文定理 3.3 还说明，若各个被测点都是非有理点，可以通过修正目标高度去掉这项限制。

### 为什么叫“谱”？

参数 $u$ 允许我们在不同频率区间选取不同的代数点和测量阶数。在素数 $p$ 处，频率 $u,pu,p^2u,\ldots$ 通过 Frobenius 作用彼此关联。它们可能测量同一份局部信息，因此需要扣除重叠贡献。

在无穷位，将变量换成 $s=1/u$ 后，不同区间的相互作用出现两个积分核

$$
\frac1{|s-s'|},\qquad \frac1{s+s'}.
$$

前者涉及不同正频率区间之间的作用，后者涉及频率与关于零点的反射之间的作用。相应项的符号还与代数点是否相同、是否互为复共轭有关。这些作用构成定理右侧的二次型。

### 为什么叫“绝对”？

一个重要性质是，扩到更大的有限伽罗瓦数域后，定理两侧和稳定性检验都不变。估计中没有随代数点次数增长而额外增加的误差项。

例如，若辅助点 $s$ 满足 $s^k=t$，则标准绝对 Weil 高度满足

$$
h(s)=\frac1k h(t).
$$

这使得开根有机会降低辅助点的高度。开根也会改变局部赋值，因此仍然要证明局部贡献保留得足够多。五次幂分支中出现的两个不同对数系数，正好展示了这种比较。

## 五、高阶局部信息如何识别高次幂？

普通赋值记录一个数被素数整除了多少次。论文还借助 Fontaine 的 $A_{\mathrm{inf}}$ 环，比较代数提升和乘法提升，考察一阶提升后还能保留多少整除信息。

把局部目标移到零点，取满足 $\nu_v(t)\ge 0$ 的局部坐标 $t$，并归一化使 $\nu_v(p)=\log p$。两层信息写为

$$
c_v=\nu_v(t),\qquad d_v=\min\{c_v,\nu_v(\partial t)\}.
$$

这里的 $\partial t$ 来自两种局部提升之差的一阶项，不能直接套用普通微积分的求导公式。

根据原论文第 1.1 节，若素位非分歧且 $t=p^m u$，其中 $m>0$，$u$ 为局部单位，则

$$
c_v=m\log p,\qquad
d_v=
\begin{cases}
(m-1)\log p,&p\nmid m,\\
m\log p,&p\mid m.
\end{cases}
$$

在 $p\nmid m$ 时，各重数对应的保留比例如下。

| 素因子重数 $m$ | 第一层 $c_v/\log p$ | 第二层 $d_v/\log p$ | 保留比例 $d_v/c_v$ |
|---:|---:|---:|---:|
| 1 | 1 | 0 | 0% |
| 2 | 2 | 1 | 50% |
| 3 | 3 | 2 | 66.7% |
| 4 | 4 | 3 | 75% |
| 5 | 5 | 4 | 80% |
| 7 | 7 | 6 | 85.7% |
| 11 | 11 | 10 | 90.9% |
| 100 | 100 | 99 | 99% |

单重零点在第二层没有留下贡献，五重零点却能保留至少五分之四。这正是高次幂所提供的优势。分歧素位需要单独分析，在 $\mathbb Q(i)$ 中尤其要注意素数 2。

原论文引理 2.4 给出单独频率下的一阶和二阶贡献。记 $s=uw_v$，则

$$
I_1(s)=\min\left\{\frac{s}{2},c-\frac{s}{2}\right\},
\qquad
I_2(s)=\min\{s,d,2c-s\}.
$$

当 $d>0$ 时，二阶贡献在 $d\le s\le 2c-d$ 上达到 $d$。选择合适的频率区间和权重，就可以让更多频率落在这个区间内。

本项目的 [`Flag.psi`](src/Conjectures/Erdos/Oai14Beal/CalibrationPart01.lean#L140) 给出了对应的二层积分表达式。

```lean
def psi (band : Band) : ℝ :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u))
    ∂(volume.map exp)
```

这里的被积函数等于 $I_2(uw_v)/u$，再按对数频率测度 $du/u$ 积分，便得到 $I_2(uw_v)\,du/u^2$。

## 六、完整算例：$2^{152}$ 的高度界从哪里来？

考虑本原方程

$$
a^5+b^5=c^r,\qquad r\ge5.
$$

下面先推导范数上界。这一步只需要 $r\ge 5$。后续利用因式分解排除解时，再使用约化后的 $r$ 为素数这一条件。

### 第一步　抽取高次幂的共同性质

项目在 [`TwinDepth.Deep`](src/TwinDepth.lean#L433) 中定义

```lean
def Deep (n : ℕ) (z : G) : Prop :=
  ∀ t : G, Prime t → t ∣ z → t^n ∣ z
```

这表示 $z$ 的每个素因子都至少出现 $n$ 次。显然 $a^5,b^5,-c^r$ 都满足 $\operatorname{Deep}_5$。证明因此还能处理更一般的三个高重数项之和为零的问题。

### 第二步　选择辅助点，压低无穷位的高度系数

把 $a^5,b^5,-c^r$ 重新排序，记为 $S,T,U$，使得

$$
S+T+U=0.
$$

范数为偶数等价于被 $1+i$ 整除。由两两互素，至多一个项的范数是偶数。选取两个奇范数项 $S,T$，并令 $L=N(S)\ge N(T)$。三角不等式给出

$$
N(U)=|S+T|^2\le 4L.
$$

证明使用四次覆盖和高斯整数的两个共轭嵌入构造辅助代数点。可参阅 [`turn_frame`](src/TwinDepth.lean#L638) 与 [`global_of_spectral`](src/FifthCyclicPart03.lean#L1491)。此时[无穷位的估计](src/TwinDepth.lean#L597)为

$$
\begin{aligned}
\log\bigl(N(T)^{1/4}+N(U)^{1/4}\bigr)
&\le \frac14\log L+\log(1+\sqrt2)\\
&\le \frac14\log L+0.882.
\end{aligned}
$$

关键在于 $\log L$ 前面的系数降到了 $1/4$。

### 第三步　用局部整除性给出下界

两个共轭嵌入的赋值相加，可以恢复范数的素因子重数。这源于恒等式 $z\bar z=N(z)$，具体见 [`sum_val`](src/TwinDepth.lean#L113)。

结合五次幂的高重数性质、局部二层估计和频率参数选择，项目证明以下参数有效：

$$
j=0.56758,\qquad \tau=\frac78.
$$

其中 $\tau$ 用来控制素数 2 处的损失。所有有限素位汇总后，局部贡献的下界为

$$
\frac{0.56758}{2}\log L-\frac78\log2.
$$

### 第四步　比较两边的增长速度

[`TwinDepth.sharp_comparison`](src/TwinUpper.lean#L41) 将局部下界与无穷位估计、显式修正项合并。在 $9\le 0.882+\frac14\log L$ 时得到

$$
\frac{0.56758}{2}\log L-\frac78\log2
\le 0.882+\frac14\log L+2.020.
$$

若上述条件不成立，直接就有 $\log L<4(9-0.882)$，已经足够。其余情形将不等式移项，得到

$$
\boxed{0.03379\log L\le 2.902+\frac78\log2.}
$$

这里最重要的数值关系是

$$
\underbrace{0.28379}_{\text{局部贡献系数}}
>
\underbrace{0.25}_{\text{全局高度系数}}.
$$

两者的差为正，因此可以除以它，得到

$$
\log_2 L
\le\frac{2.902+\frac78\log2}{0.03379\log2}
\approx149.799<150.
$$

于是 $L<2^{150}$。由于第三项的范数至多为 $4L$，最终得到

$$
\boxed{\max\{N(a)^5,N(b)^5,N(c)^r\}<2^{152}.}
$$

这就是常数 152 的来历。Lean 中的 [`cut_5`](src/TwinUpper.lean#L177) 严格验证所需的参数不等式，[`fifth_height`](src/TwinUpper.lean#L185) 再将它应用到原方程。

```lean
theorem fifth_height {a b c : G} {r : ℕ} (h : Solution a b c 5 5 r)
    (hr : 5 ≤ r) : N a ^ 5 < 2^152 ∧ N b ^ 5 < 2^152 ∧ N c ^ r < 2^152 := by
  simpa only [N_pow] using deep_powers cut_5 h le_rfl le_rfl hr
```

## 七、从 $2^{152}$ 到坐标绝对值不超过 5

直接枚举范数小于 $2^{152}$ 的所有高斯整数仍然不可行。下一步利用五次幂和的特殊分解。以下重新记 $S=a+b$、$P=ab$，并假定 $r\ge 5$ 为素数。

$$
c^r=a^5+b^5=SF,\qquad F=S^4-5PS^2+5P^2.
$$

由于 $S,P$ 互素，同时整除 $S,F$ 的高斯素数只能位于 5 上方。若 $\lambda\mid 5$ 且 $\lambda\mid S$，则 $5P^2$ 恰被 $\lambda$ 整除一次，另外两项至少被它整除三次。所以 $\lambda$ 在 $F$ 中恰好出现一次。

由 $5=(2+i)(2-i)$、高斯整数的唯一分解，以及奇数次幂在高斯单位群上可逆，得到

$$
S=d^{r-1}w^r,\qquad F=d\,y^r,\qquad d\in\{1,2+i,2-i,5\}.
$$

另一方面，谱高度界给出

$$
N(S)\le4\max\{N(a),N(b)\}<2^{2+152/5}<2^{33}.
$$

当 $r\ge7$ 时，$N(w)^7\le N(w)^r\le N(S)<2^{33}$。写成 $w=u+vi$，即

$$
(u^2+v^2)^7<2^{33}.
$$

如果任一坐标的绝对值至少为 6，左侧就至少是 $36^7>2^{33}$。因此

$$
\boxed{|u|\le 5,\qquad |v|\le5.}
$$

这时只需处理有限多个 $d,w,r$，并利用同余筛限制另一个因子 $F$。项目证明剩下的候选必须满足 $F=S^4$，从而 $P=S^2$，这与 $S,P$ 互素且 $P$ 为非单位矛盾。

当 $r=5$ 时，证明分别对 $a,b,-c$ 的三个两两和进行约化，再从这些和恢复底数并作有限排除。

| 证明环节 | Lean 源码 |
|---|---|
| 分离两个因子的共同素因子 | [TwinFactor.lean](src/TwinFactor.lean) |
| 从幂范数上界推出因子上界 | [TwinBounds.lean](src/TwinBounds.lean) |
| 限制辅助变量坐标，完成 $r\ge7$ 的模筛 | [TwinLarge.lean](src/TwinLarge.lean#L25) |
| 处理 $r=5$ 并合并两个分支 | [TwinJoin.lean](src/TwinJoin.lean#L11) |

## 八、谱高度方法在完整分类中的位置

项目先把指数约化到集合

$$
\mathcal D=\{3,4\}\cup\{p:p\text{ 是至少为 }5\text{ 的素数}\}.
$$

若 $n=md$ 且 $d\in\mathcal D$，即可将 $a^n$ 改写成 $(a^m)^d$。约化保持本原性。最后留下的解的底数范数为 2 或 5，两者都是有理素数，因此 $N(a)^m\in\{2,5\}$ 迫使 $m=1$，还原时不会产生新的合数指数解。

至少有一个约化指数大于 4 的情形，被分成 [39 个排除命题](src/GBSpec.lean)。一个命题可以同时处理无限多组指数，详见[中文论文第四节](paper/proof.tex#L214)。以下是几个实际使用的界。

| 方程或条件 | 已证明的范数界 | 后续处理 |
|---|---|---|
| 三个指数均至少为 4 | 三个幂的范数均小于 $2^{221}$ | [进一步分支约化](src/TwinUpper.lean#L156) |
| 三个指数均至少为 5 | 三个幂的范数均小于 $2^{152}$ | [五次幂分支的因式分解和模筛](src/TwinUpper.lean#L177) |
| $a^3+b^m=c^n$，$m,n$ 为至少 11 的素数 | 排序后 $N(b)^m<2^{82}$，$N(c)^n<2^{135}$ | [模立方剩余筛](src/JoinedCase18.lean#L2787) |
| $a^3+b^4=c^5$ | $N(b)^4,N(c)^5<2^{192}$ | [Klein 形式、短向量与三次型约化](src/Conjectures/GaussianBeal/KleinFull/Height.lean#L75) |

### 一个立方与两个任意大的素数次幂

对 $a^3+b^m=c^n$，可通过交换两项并对立方底数取负，令 $U=N(b)^m\le V=N(c)^n$。[`DualHeight.bound`](src/JoinedCase18.lean#L2787) 结合共线情形的整数归约和非共线情形的两条谱估计，推出

$$
U<2^{82},\qquad V<2^{135},\qquad m<82,\qquad n<135.
$$

这一步同时限制了两个原本独立且任意大的指数。接下来在有限域中检验 $c^n-b^m$ 是否可能为立方。

例如，因为 $5^2\equiv-1\pmod{13}$，可以把 $u+vi$ 映到 $u+5v\bmod 13$。若 $m=n=11$，且 $b,c$ 的像分别为 2 和 3，则

$$
3^{11}-2^{11}\equiv3^{-1}-2^{-1}\equiv9-7=2\pmod{13}.
$$

模 13 的立方剩余只有 $0,1,5,8,12$，因此一次检验就排除了具有这一对剩余类的全部底数。

### 最后的困难分支 $(3,4,5)$

对 $a^3+b^4=c^5$，[`GKlein.height`](src/Conjectures/GaussianBeal/KleinFull/Height.lean#L75) 先证明 $N(b)^4,N(c)^5<2^{192}$。令

$$
(X,Y,Z)=(b^2,a,-c),
$$

就得到 $X^2+Y^3+Z^5=0$，且 $X$ 必须为平方。证明再利用 Klein 二十面体形式、整提升和短向量估计，得到一个关键辅助高斯整数 $n$ 满足 $N(n)<8$，随后通过三次型约化和有限检验排除候选。详见[中文论文第七至八节](paper/proof.tex#L345)。

### 唯一解如何留下来？

只剩下指数 3 和 4 时，证明还需分别处理 $(3,3,3)$、$(4,4,4)$、一个立方配两个四次幂，以及两个立方配一个四次幂的情况。最后一类通过下降法得到 $N(c)=2$，再考察两个立方底数的和与差，确定底数为 $-2+i$ 和 $-2-i$。详见[中文论文第三节](paper/proof.tex#L164)。

## 九、与 ABC 猜想的关系

先在正整数上作比较。设 $A+B=C$ 且三者互素，定义根基

$$
\operatorname{rad}(ABC)=\prod_{p\mid ABC}p.
$$

ABC 猜想预言，对任意 $\varepsilon>0$，存在常数 $K_\varepsilon$，使得

$$
C\le K_\varepsilon\operatorname{rad}(ABC)^{1+\varepsilon}.
$$

代入 $A=a^x$、$B=b^y$、$C=c^z$。因为三者为正且 $A,B<C$，所以

$$
\operatorname{rad}(ABC)\le abc\le C^{1/x+1/y+1/z}.
$$

这将给出

$$
C\le K_\varepsilon C^{(1+\varepsilon)(1/x+1/y+1/z)}.
$$

当 $1/x+1/y+1/z<1$ 时，可以选取充分小的 $\varepsilon$，使右侧 $C$ 的指数严格小于 1，从而在固定指数下得到高度有界性。

两种方法都利用了同一现象。一个数的素因子重数越高，只计一次的素因子乘积相对于原数就越小。谱高度方法还会利用更高层的局部逼近信息，并根据具体方程选择辅助点与频率参数。

| 比较项 | ABC 猜想的一般表述 | 本项目应用的谱高度方法 |
|---|---|---|
| 主要信息 | 素因子集合及其根基 | 多层局部逼近、频率和高度 |
| 常数 | 预言 $K_\varepsilon$ 存在，通常不指定数值 | 针对具体分支证明显式数值 |
| 用于有限搜索 | 还需要有效常数 | 已得到可用于后续约化的明确范围 |

这里的类比解释了两种方法为何都能产生高度控制。项目没有把 ABC 猜想当作前提，这些分支的结果也不能推出完整的 ABC 猜想。

## 十、Lean 实际证明了什么？

需要区分**原论文的一般定理**与**项目实际使用的谱估计**。定理 2.1 允许多个频率区间和任意正整数阶数。本文追踪的五次幂分支使用单个频段与两层局部信息。OpenAI 的[形式化范围说明](https://github.com/openai/math/blob/main/lean/docs/385.md)也指出，Beal 的 Lean 证明与论文证明有所不同，相关预印本的全部主结果并未一并形式化。

本仓库中，五次幂分支实际使用的谱不等式有 Lean 证明。可以按下表追踪它如何进入最终分类。

| 步骤 | 声明及位置 | 作用 |
|---|---|---|
| 1 | [`SpectralInequality`](src/Conjectures/Erdos/Oai14Beal/CalibrationPart01.lean#L205) | 在全虚伽罗瓦数域中定义所需不等式 |
| 2 | [`Spectral.inequality`](src/FifthSpectralBoundPart01.lean#L1854) | 证明上述命题 |
| 3 | [`global_of_spectral`](src/FifthCyclicPart03.lean#L1491) | 结合局部估计得到循环覆盖所需的全局界 |
| 4 | [`sharp_comparison` 的调用](src/TwinUpper.lean#L116) | 将已证明的谱不等式传入比较定理 |
| 5 | [`fifth_height`](src/TwinUpper.lean#L185) | 推出 $2^{152}$ 的范数上界 |
| 6 | [`Twin.solve`](src/TwinJoin.lean#L27) | 利用上界排除 $(5,5,r)$ 分支 |
| 7 | [`HeleniusUnique`](HeleniusEndToEnd.lean#L10) | 合并各分支，得到最终分类 |

例如，命题的定义为

```lean
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound
```

而 [FifthSpectralBoundPart01.lean](src/FifthSpectralBoundPart01.lean#L1854) 中给出了 `theorem inequality : SpectralInequality := by` 的证明。虽然中间引理可以把谱不等式写成参数，但在应用时，项目明确传入了已证明的 `OAI.NumberTheory.Beal.Spectral.inequality`。

### 核验范围

撰写本文时，使用仓库已有的编译结果运行了下列检查。

```lean
import HeleniusEndToEnd

#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms TwinDepth.fifth_height
#print axioms Conjectures.GaussianBeal.HeleniusUnique
```

三个声明的公理报告均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。这表明所检查的证明没有将谱高度不等式另列为公理。

离线命令 `./verify.sh --sources` 也已通过，确认 2,958 个可达项目模块的源码散列与清单一致，并以整数运算复核了全部 24 个有序解。此次检查使用了已有构建，没有从零重新编译全部模块，也没有独立审查原论文全部 207 页的证明。完整复现方法见[中文 README](README.zh.md)，移植和修改记录见[证明来源](SOURCES.md)。

## 十一、总结

整个证明有四个相互配合的层次。

| 层次 | 数学工具 | 要解决的问题 |
|---|---|---|
| 全局估计 | 绝对谱高度不等式 | 解的大小为什么受到限制 |
| 分支约化 | 高斯整数唯一分解、局部赋值、代数覆盖 | 如何得到足够强的显式上界 |
| 候选排除 | 下降法、Klein 形式、格点约化、同余筛 | 如何排除上界以内的候选 |
| 完整性验证 | Lean 形式化和有限证书 | 如何保证所有分支和候选均已覆盖 |

谱高度方法的核心在于，高次幂使素因子以高重数出现，因而能在高阶局部测量中保留更多整除信息。对于合适的辅助点和参数，如果局部贡献随高度增长的速度严格超过全局高度代价的增长速度，就会得到

$$
\alpha\log H\le\beta\log H+C,\qquad \alpha>\beta.
$$

于是

$$
\boxed{H\le\exp\left(\frac{C}{\alpha-\beta}\right).}
$$

在五次幂分支中，这个差具体等于 $0.28379-0.25=0.03379$。它给出了 $2^{152}$ 的范数上界。唯一分解再把一个辅助变量的坐标缩小到 $[-5,5]$，使得有限排除成为可能。这条从局部整除性到显式上界、再到有限验证的推导，体现了谱高度不等式在整个分类证明中的作用。
