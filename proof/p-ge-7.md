# 局部域上二次型与三次型的非平凡公共零点

**摘要**：本文研究 $p$ 进域上同时由一个二次齐次多项式与一个三次齐次多项式构成的方程组的 Artin 型猜想。设 $K$ 为任意 $p$ 进域（即 $\mathbb Q_p$ 的有限扩张），其剩余域 $\mathbb F_q$ 满足特征 $p\ge 5$ 且基数 $q\ge 7$。本文证明：对一切 $n\ge 14$，任意二次齐次多项式 $Q\in K[X_1,\dots,X_n]$ 与任意三次齐次多项式 $C\in K[X_1,\dots,X_n]$（允许零多项式、退化与奇异情形）在 $K^n$ 中必存在非平凡公共零点。特别地，取 $K=\mathbb Q_p$，该结论对一切素数 $p\ge 7$ 与一切 $n\ge 14$ 无条件成立。以文中列明的经典单型、格与低亏格曲线结果为前提，本文不依赖既有混合型结论，自足地分两部分完成证明：其一，建立允许 $K$-线性倍数的 $(\omega_1,\omega_2)$-正增益约化框架（$\omega_1=\frac{19}{6},\ \omega_2=\frac{9}{4}$），借助子空间 Gauss 引理与有限 $u_1$-抬升过程，在任意 $p$ 进域上证明具有无穷正增益约化链的系统必有非平凡零点；其二，针对约化系统的模 $\pi$ 约化，在 $\operatorname{char}(\mathbb F_q)\ge 5,\ q\ge 7$ 上绕开一般四次超曲面的定量 Bertini 切片，通过秩 $4$ 退化消元、商空间平移核分岔约化、$x_2=0$ 超平面击穿与仿射各向同性平面三次切片，给出非奇异 $\mathbb F_q$-零点存在性的自足证明，最后由系统 Hensel 引理提升至 $K$。

**关键词**：Artin 型猜想；$p$ 进域；二次型与三次型；$p$ 进极小化；有限域非奇异零点；仿射各向同性平面切片

---

## 1 引言与主要结果

设 $K$ 为 $p$ 进域（即 $\mathbb Q_p$ 的有限扩张），$F_1,\dots,F_r\in K[X_1,\dots,X_n]$ 分别为次数 $d_1,\dots,d_r$ 的齐次多项式。在 Artin 文集序言中，Lang 与 Tate [1, Preface, p. x] 转述了 Artin 关于 $\mathbb Q_p$ 的单式 $C_2$ 猜想（单个次数 $d$ 的齐次多项式在 $n>d^2$ 元时有非平凡零点）；多式平方和形式的 Artin 型猜想（参见 Zahid [20, p. 2441, eq. (5)] 与 [19, 作者稿 v1 第 1 页]）进一步探讨当 $n>\sum_{i=1}^r d_i^2$ 时方程组 $F_1=\cdots=F_r=0$ 在 $K^n$ 中是否存在非平凡公共零点。虽然 Terjanian [16] 通过 $\mathbb Q_2$ 上 $18$ 元四次型否定了一般情形，且由 Ax–Kochen 定理 [2]（亦见 Zahid [19, 作者稿 v1 第 1 页]），固定次数向量 $(d_1,\dots,d_r)$ 与扩张次数 $[K:\mathbb Q_p]$ 后，当剩余特征充分大时方程组必有非平凡零点，但对低次数单型与双型系统，显式确定门槛仍是局部丢番图几何中的核心问题。单个二次型的经典充分界为 $n\ge 5$（Hasse [8]）。单个三次型的充分界为 $n\ge 10$。Dem'yanov [5] 处理了剩余特征不为 $3$ 的情形，Lewis [11] 与 Springer [15] 的结果覆盖全部剩余特征（可对照 Pourchet [21, 定理 3，原刊第 18-02 页，Numdam PDF 第 3 页]）。对两个二次型，Dem'yanov [6] 先证明了 $n\ge 9$ 即充分，Birch–Lewis–Murphy [3] 后来给出另一证明。

对于一个二次型与一个三次型构成的混合系统，上述平方和门槛为 $n>2^2+3^2=13$，即 $n\ge 14$。Zahid [19, arXiv:1001.1055v1 定理 1]（刊本见 J. London Math. Soc. (2) **84** (2011), no. 3, 612–630）推广了 Schmidt [14] 的 $p$ 进极小化方法，并在剩余域上结合 Cafure–Matera [4, Corollary 3.2]（由 Zahid [19, 作者稿 v1 第 18 页引理 13] 引用）的定量 Bertini 切片估计，给出 $n\ge 14$ 且 $q>293$ 的充分条件。Dumke [7]（哥廷根大学博士论文，2014 年；引言印刷第 3 页 / PDF 第 10 页定理 2，第 4 章 PDF 第 31–33 页证明）给出 $n\ge 14$、$q>37$ 且剩余特征 $p\ge 13$ 的充分条件（对 $K=\mathbb Q_p$ 即 $p\ge 41$）。本文以列明的经典单型、格与低亏格曲线结果为前提，不依赖既有混合型文献结论，给出剩余特征 $p\ge 5$ 且 $q\ge 7$ 时（特别地对 $\mathbb Q_p$ 上一切素数 $p\ge 7$）的自足证明（注：Zahid [19] 的 $q>293$ 涵盖若干剩余特征为 $2,3$ 的扩域，故本文并不完全覆盖 [19] 的全部适用域）。

以下约定：零多项式可视为任意指定次数的齐次多项式。

**定理 1.1**（主定理） 设 $K$ 为任意 $p$ 进域，其剩余域 $\mathbb F_q$ 的特征为 $p\ge 5$ 且基数满足 $q\ge 7$。对任意正整数 $n\ge 14$，任取同一组变元上的二次齐次多项式 $Q\in K[X_1,\dots,X_n]$ 和三次齐次多项式 $C\in K[X_1,\dots,X_n]$（允许其中一个或两个为零多项式，允许交叉项、退化与奇异情形），均存在向量 $x\in K^n\setminus\{0\}$ 使得
$$
Q(x)=C(x)=0.
$$

**推论 1.2** 对任意素数 $p\ge 7$ 与任意正整数 $n\ge 14$，任意二次齐次多项式 $Q\in\mathbb Q_p[X_1,\dots,X_n]$ 与任意三次齐次多项式 $C\in\mathbb Q_p[X_1,\dots,X_n]$ 在 $\mathbb Q_p^n$ 中均存在非平凡公共零点。

本文证明结构如下。第 2 节先给出等价关系、$h$-不变量、平移核与阶的坐标无关定义，随后建立允许 $K$-线性倍数的 $(\omega_1,\omega_2)$-正增益约化体系（权重 $\omega_1=\frac{19}{6},\ \omega_2=\frac{9}{4}$），证明单步约化双向保持非平凡公共零点存在性、复合传递性与增益可加性，并用子空间 Gauss 引理与有限 $u_1$-抬升过程在列明经典单型与格引理的前提下，对一切 $p$ 进域证明：凡具有无穷正增益约化链的 $14$ 元系统必有非平凡 $K$-零点，而有限步终止所得的 $\Omega$-约化系统的模 $\pi$ 约化满足 $h$-不变量条件 $(\star)$。第 3 节在特征 $\ge 5$ 且 $q\ge 7$ 的有限域 $\mathbb F_q$ 上，独立证明任何满足 $(\star)$ 的系统必有非奇异 $\mathbb F_q$-零点：先建立整除引理、低亏格曲线的非奇异仿射点数下界与 $o(F)\ge 4$ 三次型的避超平面非奇异零点定理（定理 3.4），再对 $\operatorname{rank}(g)=4$ 与 $\operatorname{rank}(g)\ge 5$ 分支收口；后者经由 $x_2=0$ 超平面击穿归约至残余标准型 $(\dagger)$，并由仿射各向同性平面三次切片定理（定理 3.11）与 $h$-不变量余维矛盾彻底闭合。第 4 节汇总证明定理 1.1 与推论 1.2，并精确指出本方法在剩余特征 $p\in\{2,3,5\}$ 处的数学边界。

---

## 2 基本不变量与 $p$ 进 $(\omega_1,\omega_2)$-极小化

### 2.1 等价关系、$h$-不变量、平移核与阶

设 $\mathbb F$ 为任意域，$V=\mathbb F^n$，记 $V^*$ 为 $V$ 上的线性型空间。本节对三次齐次多项式 $f$ 与二次齐次多项式 $g$ 统一约定以下记号。

1. **等价关系**：称 $V$ 上的（三次型，二次型）对 $(f,g)$ 与 $(f',g')$ 在 $\mathbb F$ 上**等价**，若存在 $\tau\in\mathrm{GL}(V)$ 与线性型 $l\in V^*$ 使得
   $$
   f'(x)=(f-lg)(\tau x),\qquad g'(x)=g(\tau x).
   $$
   显然这构成等价关系；此外，对 $f$ 或 $g$ 分别乘以非零标量虽不在上述等价定义内，但同样保持公共零点集、非奇异公共零点集及下文全部不变量。

2. **$h$-不变量（最小消没余维）**：对单型 $\phi\in\mathbb F[x_1,\dots,x_n]$，定义
   $$
   h(\phi) := \min\big\{\operatorname{codim}_V(W) : W\subset V\text{ 为线性子空间，且 }\phi|_W\equiv 0\text{（作为多项式恒为零）}\big\}.
   $$
   等价地，$h(\phi)$ 是存在 $\tau\in\mathrm{GL}(V)$ 使 $\phi(\tau x)$ 落入理想 $(x_1,\dots,x_h)\subset\mathbb F[x_1,\dots,x_n]$ 的最小非负整数 $h$（特别地 $h(0)=0$）。对系统 $(f,g)$，定义
   $$
   h(f,g) := \min\big\{\operatorname{codim}_V(W) : W\subset V\text{ 为线性子空间，且 }f|_W\equiv 0,\ g|_W\equiv 0\big\}.
   $$
   （注：Zahid [19, 作者稿 v1 第 3、9 页] 的文字定义中将上述存在量词写为“for all systems equivalent to $F$”；实质推导均按存在合适坐标的最小消没余维使用。）若 $f|_W\equiv 0,\ g|_W\equiv 0$，则 $(f-lg)|_W\equiv 0$ 对一切 $l\in V^*$ 自动成立。因此 $h(g)$、$\min_{l\in V^*} h(f-lg)$ 与 $h(f,g)$ 均为 $\mathbb F$-等价及各型独立非零缩放下的不变量。进一步，若线性子空间 $W\subset V$ 满足 $g|_W\equiv 0$，则对任意使 $(f|_W)|_{W_1}\equiv 0$ 的子空间 $W_1\subset W$ 均有 $f|_{W_1}\equiv 0,\ g|_{W_1}\equiv 0$，故 $\operatorname{codim}_W(W_1)=\operatorname{codim}_V(W_1)-\operatorname{codim}_V(W)\ge h(f,g)-\operatorname{codim}_V(W)$，取最小值即得限制不等式
   $$
   h(f|_W)\ge h(f,g)-\operatorname{codim}_V(W).
   $$

3. **平移核 $\ker(\phi)$ 与阶 $o(\phi),\ o(f,g)$**：对任意域 $\mathbb F$ 上次数 $d\in\{2,3\}$ 的齐次型 $\phi$，定义其**平移核**为
   $$
   \ker(\phi) := \big\{u\in V : \phi(v+tu)=\phi(v)\text{ 作为 }(v,t)\text{ 的多项式恒等}\big\}.
   $$
   在**任意特征**下，$\ker(\phi)$ 均为 $V$ 的线性子空间：若 $u_1,u_2\in\ker(\phi)$ 且 $c_1,c_2\in\mathbb F$，则作为 $(v,t)$ 的多项式恒有 $\phi(v+t(c_1u_1+c_2u_2))=\phi((v+tc_1u_1)+tc_2u_2)=\phi(v+tc_1u_1)=\phi(v)$。且对任意 $u\in\ker(\phi)$ 与 $v\in V$，将多项式恒等式 $\phi(v+u)=\phi(v)$ 对 $v$ 求梯度即得 $\nabla\phi(v+u)=\nabla\phi(v)$。

   当 $\operatorname{char}(\mathbb F)=0$ 或 $\operatorname{char}(\mathbb F)>d$（即二次型要求 $\operatorname{char}(\mathbb F)\ne 2$，三次型要求 $\operatorname{char}(\mathbb F)=0$ 或 $\operatorname{char}(\mathbb F)\ge 5$）时，存在唯一的对称 $d$-重线性型 $M_\phi$ 使 $\phi(v)=M_\phi(v,\dots,v)$，由 Taylor 展开得方向导数 $D_u\phi(v)=d\,M_\phi(u,v,\dots,v)$，于是平移核恰与方向导数核一致：
   $$
   \ker(\phi) = \{u\in V : D_u\phi\equiv 0\} = \{u\in V : M_\phi(u,v_1,\dots,v_{d-1})=0,\ \forall\,v_i\in V\}.
   $$
   定义单型 $\phi$ 的**阶**为
   $$
   o(\phi) := \min\big\{r\in\mathbb Z_{\ge 0} : \exists\,\tau\in\mathrm{GL}(V)\text{ 使 }\phi(\tau x)\text{ 仅显式含变元 }x_1,\dots,x_r\big\}.
   $$
   将 $\ker(\phi)$ 的一组基扩充为 $V$ 的基可知，在任意特征下恒有 $o(\phi)=\dim(V/\ker(\phi))$；商空间 $V/\ker(\phi)$ 上自然诱导的型 $\bar\phi$ 满足 $o(\bar\phi)=\dim(V/\ker(\phi))$（称为**非退化**）。若 $g$ 为奇特征下二次型，则 $\ker(g)=\{u\in V:\nabla g(u)=0\}$、$o(g)=\operatorname{rank}(g)$，且 $h(g)=\operatorname{rank}(g)-w(g)$，其中 $w(g)$ 为 $\bar g$ 在 $V/\ker(g)$ 上的 Witt 指数（极大各向同性子空间维数）。一般地恒有 $h(\phi)\le o(\phi)$。

   定义系统 $(f,g)$ 的**阶**为
   $$
   o(f,g) := \min\big\{m\in\mathbb Z_{\ge 0} : \exists\text{ 与 }(f,g)\text{ 等价的系统 }(f',g')\text{ 仅显式含 }x_1,\dots,x_m\big\}.
   $$
   同样由基扩充立即得 $o(f,g)=\min_{l\in V^*}\dim\big(V/(\ker(f-lg)\cap\ker(g))\big)$ 且 $h(f,g)\le o(f,g)$。特别地，当 $(f,g)$ 在 $m=o(f,g)$ 个变元上表达时，对**一切** $l\in V^*$ 均有 $\ker(f-lg)\cap\ker(g)=\{0\}$。

---

### 2.2 允许 $K$-线性倍数的正增益约化与极小化定理

本节设 $K$ 为任意 $p$ 进域，记其整数环为 $\mathcal O_K$，一致化子为 $\pi$，正规化赋值为 $v:K\to\mathbb Z\cup\{+\infty\}$（$v(\pi)=1$），剩余域为 $\mathbb F_q=\mathcal O_K/\pi\mathcal O_K$。取定 $n=14$ 及权重
$$
\omega_1 := \frac{19}{6} > 3,\qquad \omega_2 := \frac{9}{4} > 2.
$$
对非零多项式 $P\in K[z_1,\dots,z_s]$，记其容度（全部系数赋值的最小值）为 $c(P)\in\mathbb Z$，约定 $c(0)=+\infty$。由离散赋值环上的 Gauss 引理，对任意 $P,Q\in K[z_1,\dots,z_s]$ 有 $c(PQ)=c(P)+c(Q)$。

**定义 2.1**（正增益约化步关系） 对 $(F,G),(F',G')\in\mathcal O_K[x_1,\dots,x_{14}]^2$（$F,F'$ 为三次型，$G,G'$ 为二次型），称存在从 $(F,G)$ 到 $(F',G')$ 的**正增益约化步**，记作 $(F,G)\succ_\Omega (F',G')$，若存在矩阵 $\tau\in M_{14}(\mathcal O_K)\cap\mathrm{GL}_{14}(K)$、非负整数 $c_1,c_2\in\mathbb Z_{\ge 0}$ 及线性型 **$L\in K[x_1,\dots,x_{14}]$**，使得
$$
F'(x) = \pi^{-c_1}\big(F(\tau x)+L(\tau x)G(\tau x)\big)\in\mathcal O_K[x],\qquad
G'(x) = \pi^{-c_2}G(\tau x)\in\mathcal O_K[x],
$$
且其**增益**满足
$$
\gamma(\tau,c_1,c_2) := \omega_1 c_1 + \omega_2 c_2 - v(\det\tau) > 0.
$$
若 $(F,G)\in\mathcal O_K[x_1,\dots,x_{14}]^2$ 不存在任何正增益后继（即不存在 $(F',G')\in\mathcal O_K[x_1,\dots,x_{14}]^2$ 满足 $(F,G)\succ_\Omega (F',G')$），则称 $(F,G)$ 是 **$\Omega$-约化的**。若存在无穷正增益约化链
$$
(F,G) = (F^{(0)},G^{(0)}) \succ_\Omega (F^{(1)},G^{(1)}) \succ_\Omega (F^{(2)},G^{(2)}) \succ_\Omega \cdots,
$$
则称 $(F,G)$ 是 **$\Omega$-无底的**。

注意关系 $\succ_\Omega$ 并非严格偏序：例如零系统 $(0,0)$ 满足 $(0,0)\succ_\Omega (0,0)$（取 $\tau=I_{14},\ c_1=1,\ c_2=0,\ L=0$，增益为 $\omega_1>0$），从而存在正增益自环（且自然属于 $\Omega$-无底情形）。对任意系统 $(F,G)\in\mathcal O_K[x_1,\dots,x_{14}]^2$，下述二分必居其一：要么 $(F,G)$ 是 $\Omega$-无底的；要么不存在以 $(F,G)$ 为起点的无穷正增益链，此时从 $(F^{(0)},G^{(0)})=(F,G)$ 出发逐次选取正增益后继的过程必在有限步（含 $0$ 步）内终止于某个 $\Omega$-约化系统 $(F^*,G^*)\in\mathcal O_K[x_1,\dots,x_{14}]^2$。

**注 2.2**（为何在定义 2.1 中放宽为 $L\in K[x]$） 在 Zahid [19, 作者稿 v1 第 2、5–7 页] 中，约化矩阵要求 $(1,2)$ 项具有形式 $\pi^{-c_1}G_{12}(x)$ 且 $G_{12}\in\mathcal O_K[x]$。然而两步变换 $F^{(1)}=T_1 F_{\tau_1}$ 与 $F^{(2)}=T_2 F^{(1)}_{\tau_2}$ 复合后，对应的新 $(1,2)$ 因子为 $G_{12,1}(\tau_2 x)+\pi^{c_1-c_2}G_{12,2}(x)$，当 $c_1<c_2$ 时未必保持在 $\mathcal O_K[x]$ 中。具体地，取 $G(y)=y_1y_2+y_3^2+y_4^2$、$F(y)=y_1^3+y_2^3+y_3^3+y_4^3$（$n=14$）及任意整数 $k\ge 1$：第一步取 $L_1=0,\ c_1=0,\ c_2=2k$，$\tau_1:(y_1,y_2,y_3,y_4,y_{\ge 5})=(x_1,\pi^{2k}(x_1+x_2),\pi^k x_3,\pi^k x_4,x_{\ge 5})$（$v(\det\tau_1)=4k$），正增益为 $2k\omega_2-4k=\frac{k}{2}>0$，得 $G^{(1)}=x_1^2+x_1x_2+x_3^2+x_4^2$、$F^{(1)}=x_1^3+\pi^{6k}(x_1+x_2)^3+\pi^{3k}(x_3^3+x_4^3)$；第二步取 $L_2=-x_1,\ c'_1=1,\ c'_2=0$，$\tau_2=\operatorname{diag}(1,\pi,\pi,\pi,1,\dots,1)$（$v(\det\tau_2)=3$），正增益为 $\omega_1-3=\frac{1}{6}>0$，得 $F^{(2)}=\pi^{-1}(F^{(1)}_{\tau_2}-x_1 G^{(1)}_{\tau_2})\in\mathcal O_K[x]$；而两步复合的 $(1,2)$ 因子为 $-\pi^{-2k}x_1\notin\mathcal O_K[x]$。此外，即使单步满足 $G_{12,k}\in\mathcal O_K[x]$，换元 $y=\tau_k x\in\Lambda_k=\tau_k\mathcal O_K^n$ 后，$G_{12,k}(\tau_k^{-1}y)$ 虽在格点 $y\in\Lambda_k$ 上取 $\mathcal O_K$ 中的整值，但在环境坐标 $y$ 下的多项式系数仍未必落入 $\mathcal O_K$，因此不能直接对 $R_{1,k}(y)=F(y)+G_{12,k}(\tau_k^{-1}y)G(y)$ 援引 $\mathcal O_K[y]$ 紧性取极限。定义 2.1 允许 $L\in K[x]$ 并在定理 2.4 中改用子空间 Gauss 引理与 $u_1$-抬升过程，彻底规避了上述两处障碍。

**引理 2.3**（零点双向保持、传递性与任意大增益）
1. 若 $(F,G)\succ_\Omega (F',G')$，则 $(F,G)$ 在 $K^{14}$ 中有非平凡公共零点当且仅当 $(F',G')$ 在 $K^{14}$ 中有非平凡公共零点。
2. 关系 $\succ_\Omega$ 具有传递性且增益相加：若 $(F,G)\succ_\Omega (F_1,G_1)$（由 $(\tau_1,c_1,c_2,L_1)$ 实现）且 $(F_1,G_1)\succ_\Omega (F_2,G_2)$（由 $(\tau_2,c'_1,c'_2,L_2)$ 实现），则 $(F,G)\succ_\Omega (F_2,G_2)$，其增益为 $\gamma(\tau_1,c_1,c_2)+\gamma(\tau_2,c'_1,c'_2)>0$。
3. 若 $(F,G)\in\mathcal O_K[x_1,\dots,x_{14}]^2$ 是 $\Omega$-无底的，则对任意正整数 $k\ge 1$，存在 $(\tau_k,c_{1,k},c_{2,k},L_k)$（$\tau_k\in M_{14}(\mathcal O_K)\cap\mathrm{GL}_{14}(K),\ c_{1,k},c_{2,k}\in\mathbb Z_{\ge 0},\ L_k\in K[x]$）使得
   $$
   \omega_1 c_{1,k}+\omega_2 c_{2,k}-v(\det\tau_k)\ge k,\qquad
   c\big(G(\tau_k z)\big)\ge c_{2,k},\qquad
   c\big(F(\tau_k z)+L_k(\tau_k z)G(\tau_k z)\big)\ge c_{1,k}.
   $$

**证明**：(1) 设 $(F,G)\succ_\Omega (F',G')$ 由 $(\tau,c_1,c_2,L)$ 实现。因 $\tau\in\mathrm{GL}_{14}(K)$ 在 $K$ 上可逆，且缩放因子 $\pi^{-c_1},\pi^{-c_2}\in K^\times$ 非零：若 $x\in K^{14}\setminus\{0\}$ 满足 $F'(x)=G'(x)=0$，令 $y:=\tau x\in K^{14}\setminus\{0\}$，则 $G(y)=\pi^{c_2}G'(x)=0$，从而 $L(y)G(y)=0$，进而 $F(y)=F(y)+L(y)G(y)=\pi^{c_1}F'(x)=0$；反之若 $y\in K^{14}\setminus\{0\}$ 满足 $F(y)=G(y)=0$，令 $x:=\tau^{-1}y\in K^{14}\setminus\{0\}$，则 $G'(x)=\pi^{-c_2}G(y)=0$ 且 $F'(x)=\pi^{-c_1}(F(y)+L(y)G(y))=0$。

(2) 令 $\tau:=\tau_1\tau_2\in M_{14}(\mathcal O_K)\cap\mathrm{GL}_{14}(K)$、$c_1^{\mathrm{tot}}:=c_1+c'_1$、$c_2^{\mathrm{tot}}:=c_2+c'_2$ 及线性型
$$
L_{\mathrm{new}}(y):=L_1(y)+\pi^{c_1-c_2}L_2(\tau_1^{-1}y)\in K[y].
$$
直接代入即得 $G_2(x)=\pi^{-c_2^{\mathrm{tot}}}G(\tau x)\in\mathcal O_K[x]$ 与 $F_2(x)=\pi^{-c_1^{\mathrm{tot}}}(F(\tau x)+L_{\mathrm{new}}(\tau x)G(\tau x))\in\mathcal O_K[x]$，且由 $v(\det(\tau_1\tau_2))=v(\det\tau_1)+v(\det\tau_2)$ 得总增益等于两步增益之和。

(3) 因 $12\omega_1=38,\ 12\omega_2=27\in\mathbb Z$，每一步正增益至少为 $\frac{1}{12}$。对无穷正增益链的前 $12k$ 步反复应用 (2) 即得总增益 $\ge k$。$\square$

在进入定理 2.4 前，我们先回顾两个将用到的经典局部结果（见 Schmidt [14, Lemmas 8, 10]；亦转述于 Zahid [19, 作者稿 v1 第 6 页引理 2–3]）：
- **Schmidt 线性型提取引理**（[14, Lemma 8]）：设 $A_1,\dots,A_l$ 与 $B_1,\dots,B_m$ 为 $\mathbb Z^N$ 上整系数线性型，$\{\mathbf x^{(k)}\}_{k\ge 1}\subset\mathbb Z^N$ 满足 $A_i(\mathbf x^{(k)})\ge 0$（$\forall i,k$）。则存在子列 $\{\mathbf y^{(k)}\}$、常数 $B$ 与整向量 $\mathbf a\in\mathbb Z^N$ 满足 $A_i(\mathbf a)\ge 0$（$\forall i$），使得对一切 $B_j(\mathbf a)>0$ 有 $\lim_{k\to\infty} B_j(\mathbf y^{(k)})=+\infty$，而对一切 $B_j(\mathbf a)\le 0$ 有 $B_j(\mathbf y^{(k)})\le B$。
- **$\mathcal O_K$-格的 Smith 标准型**（[14, Lemma 10]）：对任意满秩子格 $\Lambda\subset\mathcal O_K^n$，存在 $\mathcal O_K^n$ 的基 $(\mathbf v_1,\dots,\mathbf v_n)$ 与非负整数 $0\le u_1\le\cdots\le u_n$ 使 $\Lambda=\bigoplus_{j=1}^n\mathcal O_K\pi^{u_j}\mathbf v_j$，且 $\sum_{j=1}^n u_j=\operatorname{length}_{\mathcal O_K}(\mathcal O_K^n/\Lambda)=\log_q\#(\mathcal O_K^n/\Lambda)=v(\det A)$，其中矩阵 $A$ 的列向量构成 $\Lambda$ 的一组 $\mathcal O_K$-基（$v(\pi)=1$）。

此外，对任意 $p$ 进域 $K$，经典的单型充分变元数界成立：任意 $5$ 元二次型在 $K$ 上必有非平凡零点（Hasse [8]）；任意 $10$ 元三次型在 $K$ 上必有非平凡零点（全剩余特征情形归属 Lewis [11] 与 Springer [15]，剩余特征不为 $3$ 的情形早见于 Dem'yanov [5]；可对照 Pourchet [21, 定理 3，原刊第 18-02 页，Numdam PDF 第 3 页]）。

**定理 2.4**（$\Omega$-无底系统的零点存在性） 设 $K$ 为任意 $p$ 进域，$(F,G)\in\mathcal O_K[x_1,\dots,x_{14}]^2$ 是 $\Omega$-无底的（$F$ 三次、$G$ 二次）。则 $(F,G)$ 在 $K^{14}$ 中必存在非平凡公共零点。

**证明**：全文严格区分基向量与整数指数：粗体 $\mathbf v_{j,k},\mathbf v_j\in\mathcal O_K^{14}$ 记向量，普通体 $u_{j,k},u'_{1,k},a_j,a'_1\in\mathbb Z_{\ge 0}$ 记整数指数。

由引理 2.3(3)，对每个正整数 $k\ge 1$ 取 $(\tau_k,c_{1,k},c_{2,k},L_k)$ 使 $\Phi_k:=\omega_1 c_{1,k}+\omega_2 c_{2,k}-v(\det\tau_k)\ge k$。对子格 $\tau_k\mathcal O_K^{14}\subset\mathcal O_K^{14}$ 应用 Smith 标准型，存在 $\mathcal O_K^{14}$ 的基 $(\mathbf v_{1,k},\dots,\mathbf v_{14,k})$ 与整数 $0\le u_{1,k}\le u_{2,k}\le\cdots\le u_{14,k}$ 使 $\tau_k\mathcal O_K^{14}=\bigoplus_{j=1}^{14}\mathcal O_K\pi^{u_{j,k}}\mathbf v_{j,k}$ 且 $\sum_{j=1}^{14} u_{j,k}=v(\det\tau_k)$。右乘 $\mathrm{GL}_{14}(\mathcal O_K)$ 不改变多项式容度，故不妨设 $\tau_k e_j=\pi^{u_{j,k}}\mathbf v_{j,k}$（$1\le j\le 14$）。由 $\mathrm{GL}_{14}(\mathcal O_K)$ 的紧性，取子列使对每个 $1\le j\le 14$ 有 $\mathbf v_{j,k}\to \mathbf v_j\in\mathcal O_K^{14}$，其中 $(\mathbf v_1,\dots,\mathbf v_{14})$ 构成 $\mathcal O_K^{14}$ 的基。对 $1\le s\le 14$ 记 $W_s:=\mathrm{span}_K(\mathbf v_1,\dots,\mathbf v_s)\subset K^{14}$。

先证以下**子空间 Gauss 引理**：设沿某子列存在 $s\in\{2,5\}$ 与非负整数 $0\le u'_{1,k}\le u'_{2,k}\le\cdots\le u'_{14,k}$ 及 $c'_{2,k}\in\mathbb Z_{\ge 0}$，记 $\tau'_k e_j:=\pi^{u'_{j,k}}\mathbf v_{j,k}$，满足 $c(G(\tau'_k z))\ge c'_{2,k}$、$c(F(\tau'_k z)+L_k(\tau'_k z)G(\tau'_k z))\ge c_{1,k}$，且沿该子列有 $c_{1,k}-3u'_{s,k}\to +\infty$（当 $s=2$ 时附加条件 $c'_{2,k}-2u'_{2,k}\to +\infty$）。则 $(F,G)$ 在 $W_s$ 中有非平凡公共零点。

*子空间 Gauss 引理的证明*：令 $z_{s+1}=\cdots=z_{14}=0$，置
$$
\tilde F_k(z_1,\dots,z_s):=F\Big(\sum_{j=1}^s z_j\mathbf v_{j,k}\Big),\quad
\tilde G_k(z_1,\dots,z_s):=G\Big(\sum_{j=1}^s z_j\mathbf v_{j,k}\Big)\in\mathcal O_K[z_1,\dots,z_s],
$$
及线性型 $\lambda_k(z_1,\dots,z_s):=\sum_{j=1}^s L_k(\mathbf v_{j,k})z_j\in K[z_1,\dots,z_s]$。对任意 $1\le i\le j\le l\le s$，$z_i z_j z_l$ 在 $F(\tau'_k z)+L_k(\tau'_k z)G(\tau'_k z)$ 中的系数恰好是 $\pi^{u'_{i,k}+u'_{j,k}+u'_{l,k}}$ 乘以它在 $\tilde F_k+\lambda_k\tilde G_k$ 中的系数；因 $u'_{i,k}+u'_{j,k}+u'_{l,k}\le 3u'_{s,k}$，故
$$
c\big(\tilde F_k+\lambda_k\tilde G_k\big) \ge c_{1,k}-3u'_{s,k} \longrightarrow +\infty.
$$
置 $m_k:=\max(0,-c(\lambda_k))\in\mathbb Z_{\ge 0}$。
- 若 $\{m_k\}$ 有有界子列，则沿再取的子列有 $\lambda_k\to\lambda\in K[z_1,\dots,z_s]$，取极限得 $F|_{W_s}+\lambda\cdot G|_{W_s}\equiv 0$。当 $s=5$ 时，由 $5$ 元二次型的局部零点定理（Hasse [8]），$G|_{W_5}$ 必有非平凡零点，该零点亦为 $F$ 的零点；当 $s=2$ 时，由 $c(\tilde G_k)\ge c'_{2,k}-2u'_{2,k}\to +\infty$ 得 $G|_{W_2}\equiv 0$，从而 $F|_{W_2}\equiv 0$，$W_2\setminus\{0\}$ 全为公共零点。
- 若 $m_k\to +\infty$，写 $\lambda_k=\pi^{-m_k}\hat\lambda_k$，其中 $\hat\lambda_k\in\mathcal O_K[z_1,\dots,z_s]$ 本原（即 $c(\hat\lambda_k)=0$）。因 $c(\tilde F_k)\ge 0$，充分大时 $c(\hat\lambda_k\cdot(\pi^{-m_k}\tilde G_k))\ge 0$，由 Gauss 引理得 $\hat G_k:=\pi^{-m_k}\tilde G_k\in\mathcal O_K[z_1,\dots,z_s]$。由 $\mathcal O_K$ 紧性取子列使 $\hat\lambda_k\to\hat\lambda\in\mathcal O_K[z_1,\dots,z_s]\setminus\pi\mathcal O_K[z_1,\dots,z_s]$（非零线性型）且 $\hat G_k\to\hat G\in\mathcal O_K[z_1,\dots,z_s]$，得 $F|_{W_s}+\hat\lambda\cdot\hat G\equiv 0$ 且 $G|_{W_s}=\lim\pi^{m_k}\hat G_k\equiv 0$。因 $s\ge 2$，$\ker(\hat\lambda)\subset W_s$ 维数为 $s-1\ge 1$，其上 $F$ 与 $G$ 恒为零，即得非平凡公共零点。

下按 $F(\mathbf v_1)$ 是否为零分两情形完成定理 2.4 的证明。

**情形 1：$F(\mathbf v_1)=0$。** 对整向量序列 $\mathbf x^{(k)}=(u_{1,k},\dots,u_{14,k},c_{1,k},c_{2,k})\in\mathbb Z^{16}$ 应用 Schmidt 线性型提取引理，取非负线性型 $u_1,\ u_{j+1}-u_j\ (1\le j\le 13),\ c_1,\ c_2$ 及目标线性型 $B_0=38c_1+27c_2-12\sum_{j=1}^{14} u_j,\ c_2-2u_1,\ c_1-3u_5,\ c_2-2u_{10}$。因 $B_0(\mathbf x^{(k)})\ge 12k\to +\infty$，提取所得整向量 $\mathbf a=(a_1,\dots,a_{14},b_1,b_2)\in\mathbb Z^{16}$ 必满足 $B_0(\mathbf a)>0$，即 $0\le a_1\le\cdots\le a_{14},\ b_1,b_2\ge 0$ 且 $\frac{19}{6}b_1+\frac{9}{4}b_2>\sum_{j=1}^{14} a_j$。
- 若 $2a_{10}<b_2$：沿子列有 $c_{2,k}-2u_{10,k}\to +\infty$，故 $c(G(\sum_{j=1}^{10} z_j\mathbf v_{j,k}))\ge c_{2,k}-2u_{10,k}\to +\infty$，取极限得 $G|_{W_{10}}\equiv 0$；由 $10$ 元三次型的局部零点定理（Lewis [11]、Springer [15]），$F|_{W_{10}}$ 存在非平凡零点，即公共零点。
- 若 $2a_1<b_2$：沿子列有 $v(G(\mathbf v_{1,k}))\ge c_{2,k}-2u_{1,k}\to +\infty$，得 $G(\mathbf v_1)=0$，与 $F(\mathbf v_1)=0$ 合并即得公共零点 $\mathbf v_1\ne 0$。
- 若 $3a_5<b_1$：沿子列有 $c_{1,k}-3u_{5,k}\to +\infty$，由子空间 Gauss 引理（$s=5$）得公共零点。
- 否则同时有 $2a_1\ge b_2,\ 2a_{10}\ge b_2,\ 3a_5\ge b_1$。若 $b_2/2\le b_1/3$，则
  $$
  \sum_{j=1}^{14} a_j \ge 4a_1+9a_5+a_{14} \ge \frac{9}{2}a_1+\frac{19}{2}a_5 \ge \frac{9}{4}b_2+\frac{19}{6}b_1,
  $$
  矛盾；若 $b_1/3\le b_2/2$，则由 $2a_1\ge b_2$ 得 $a_1\ge b_2/2\ge b_1/3$ 即 $3a_1\ge b_1$，从而
  $$
  \sum_{j=1}^{14} a_j \ge 9a_1+4a_{10}+a_{14} \ge \frac{19}{2}a_1+\frac{9}{2}a_{10} \ge \frac{19}{6}b_1+\frac{9}{4}b_2,
  $$
  亦矛盾。

**情形 2：$F(\mathbf v_1)\ne 0$。** 记 $\kappa:=v(F(\mathbf v_1))\in\mathbb Z_{\ge 0}$。因 $\mathbf v_{1,k}\to\mathbf v_1$，充分大时 $v(F(\mathbf v_{1,k}))=\kappa$。对每个充分大的 $k$，固定 $(\mathbf v_{1,k},\dots,\mathbf v_{14,k})$、$u_{2,k},\dots,u_{14,k}$、$c_{1,k}$ 与 $L_k$，从初始值 $(u'_1,c'_2):=(u_{1,k},c_{2,k})$ 出发反复执行下述 **$u_1$-抬升步**，始终维持四条不变式：
$$
\begin{aligned}
\text{(I1)}\ & u_{1,k}\le u'_1\le u_{2,k}; &\qquad
\text{(I2)}\ & c\big(G(\tau' z)\big)\ge c'_2; \\
\text{(I3)}\ & c\big(F(\tau' z)+L_k(\tau' z)G(\tau' z)\big)\ge c_{1,k}; &\qquad
\text{(I4)}\ & \Phi':=\omega_1 c_{1,k}+\omega_2 c'_2-\Big(u'_1+\sum_{j=2}^{14} u_{j,k}\Big)\ge \Phi_k\ge k,
\end{aligned}
$$
其中 $\tau' e_1:=\pi^{u'_1}\mathbf v_{1,k}$，$\tau' e_j:=\pi^{u_{j,k}}\mathbf v_{j,k}$（$j\ge 2$）。置 $\Delta':=\min(c_{1,k}-3u'_1,\ u_{2,k}-u'_1)$。只要 $\Delta'\ge 4\kappa+3$，按更新前数值 $(u'_1,c'_2)$ 执行一步：
1. 取 $z=e_1$。因 $v(\pi^{3u'_1}F(\mathbf v_{1,k}))=3u'_1+\kappa<c_{1,k}$，由 (I3) 与超度量三角不等式得 $v(\pi^{u'_1}L_k(\mathbf v_{1,k}))+v(\pi^{2u'_1}G(\mathbf v_{1,k}))=3u'_1+\kappa$。记 $r':=\min_{1\le j\le 14} v(\pi^{u'_j}L_k(\mathbf v_{j,k}))\in\mathbb Z$（其中 $u'_j=u_{j,k}$ 对 $j\ge 2$），由 (I2) 得 $r'\le 3u'_1+\kappa-c'_2$，即 $3u'_1-r'\ge c'_2-\kappa$。
2. 置本原线性型 $\tilde L'(z):=\pi^{-r'}L_k(\tau' z)\in\mathcal O_K[z]$（$c(\tilde L')=0$）。由 (I1) 有 $c(F(\tau' z))\ge 3u'_1$；又由 (I3) 及 $c_{1,k}>3u'_1$，Gauss 引理给出 $c(G(\tau' z))\ge 3u'_1-r'$。记 $\bar G'(z):=\pi^{-(3u'_1-r')}G(\tau' z)\in\mathcal O_K[z]$、$\bar F'(z):=\pi^{-3u'_1}F(\tau' z)\in\mathcal O_K[z]$，则 $F(\tau' z)$ 中除 $z_1^3$ 外所有单项式系数估值均 $\ge 2u'_1+u_{2,k}=3u'_1+(u_{2,k}-u'_1)$，故 $\bar F'(z)\equiv F(\mathbf v_{1,k})z_1^3\pmod{\pi^{\Delta'}}$，进而
   $$
   \tilde L'(z)\bar G'(z) \equiv -F(\mathbf v_{1,k})z_1^3 \pmod{\pi^{\Delta'}}.
   $$
3. 写 $\tilde L'(z)=\alpha z_1+L'(z_2,\dots,z_{14})$，$\bar G'(z)=\beta z_1^2+z_1 H(z_2,\dots,z_{14})+Q(z_2,\dots,z_{14})$，记 $p_0:=v(\alpha),\ q_0:=v(\beta)$ 及 $d_L:=c(L'),\ d_H:=c(H),\ d_Q:=c(Q)$（允许 $+\infty$）。因 $\Delta'>\kappa$，比较 $z_1^3$ 项得 $p_0+q_0=\kappa$；比较 $z_1^2,z_1^1,z_1^0$ 项并应用 Gauss 引理得：
   $$
   \text{(i)}\ c(\alpha H+\beta L')\ge\Delta';\qquad
   \text{(ii)}\ c(\alpha Q+L' H)\ge\Delta';\qquad
   \text{(iii)}\ d_L+d_Q\ge\Delta'.
   $$
   置 $t:=\lfloor\frac{\Delta'-\kappa}{3}\rfloor\ge\kappa+1\ge 1$。分类核验：
   - 若 $p_0+d_H\ge\Delta'$：则 $d_H\ge\Delta'-\kappa\ge t$；由 (i) 得 $d_L\ge\Delta'-\kappa$，从而 $d_L+d_H\ge 2\Delta'-2\kappa>\Delta'$，再由 (ii) 得 $d_Q\ge\Delta'-\kappa\ge 2t$；
   - 若 $p_0+d_H<\Delta'$ 且 $d_L+d_H\ge\Delta'$：由 (i) 得 $d_H=d_L+q_0-p_0$，于是 $2d_H\ge\Delta'+q_0-p_0\ge\Delta'-\kappa$ 即 $d_H\ge\frac{\Delta'-\kappa}{2}\ge t$，再由 (ii) 得 $d_Q\ge\Delta'-\kappa\ge 2t$；
   - 若 $p_0+d_H<\Delta'$ 且 $d_L+d_H<\Delta'$：由 (i)、(ii) 得 $d_H=d_L+q_0-p_0$ 与 $d_Q=2d_L+q_0-2p_0$，代入 (iii) 得 $3d_L+q_0-2p_0\ge\Delta'$，从而 $3d_H\ge\Delta'+2q_0-p_0\ge\Delta'-\kappa$ 且 $3d_Q\ge 2\Delta'+q_0-2p_0\ge 2\Delta'-2\kappa$，即 $d_H\ge t$ 且 $d_Q\ge 2t$。
   三种情形均得 $d_H\ge t$ 与 $d_Q\ge 2t$。
4. 按更新前数值 $(u'_1,c'_2,r')$ 令
   $$
   u_1^{\mathrm{new}} := u'_1+t,\qquad c_2^{\mathrm{new}} := (3u'_1-r')+2t.
   $$
   由 $t\le\frac{u_{2,k}-u'_1-\kappa}{3}\le u_{2,k}-u'_1$ 保持 (I1)；将 $z_1\mapsto\pi^t z_1$ 代入不降多项式容度，保持 (I3)；代入 $G(\tau' z)=\pi^{3u'_1-r'}\bar G'(z)$ 得
   $$
   G(\tau'_{\mathrm{new}} z)=\pi^{3u'_1-r'}\big(\beta\pi^{2t}z_1^2+\pi^t z_1 H(z_2,\dots,z_{14})+Q(z_2,\dots,z_{14})\big),
   $$
   三项容度均 $\ge (3u'_1-r')+2t=c_2^{\mathrm{new}}$，保持 (I2)；又由 $3u'_1-r'\ge c'_2-\kappa$ 有 $c_2^{\mathrm{new}}-c'_2\ge 2t-\kappa>0$（故 $c_2^{\mathrm{new}}>c'_2\ge 0$），且
   $$
   \Phi_{\mathrm{new}}-\Phi' = \omega_2(c_2^{\mathrm{new}}-c'_2)-t \ge \frac{9}{4}(2t-\kappa)-t = \frac{7}{2}t-\frac{9}{4}\kappa \ge \frac{5}{4}\kappa+\frac{7}{2} > 0,
   $$
   保持 (I4)。

因每步 $u'_1$ 严格增加至少 $1$ 且受限于 $u_{2,k}$，迭代必在有限步后终止，产出 $(u'_{1,k},c'_{2,k})$ 满足 (I1)–(I4) 与 $\min(c_{1,k}-3u'_{1,k},\ u_{2,k}-u'_{1,k})<4\kappa+3$。对 $\mathbf x'^{(k)}=(u'_{1,k},u_{2,k},\dots,u_{14,k},c_{1,k},c'_{2,k})\in\mathbb Z^{16}$ 应用 Schmidt 线性型提取引理（非负线性型 $u'_1,\ u_2-u'_1,\ u_{j+1}-u_j\ (2\le j\le 13),\ c_1,\ c'_2$；目标线性型 $B_0=38c_1+27c'_2-12(u'_1+\sum_{j=2}^{14} u_j),\ B_1=c_1-3u'_1,\ B_2=u_2-u'_1,\ B_3=c_1-3u_2,\ B_4=c'_2-2u_2,\ B_5=c_1-3u_5,\ B_6=c'_2-2u_{10}$），得整向量 $\mathbf a'=(a'_1,a_2,\dots,a_{14},b_1,b'_2)$ 满足 $0\le a'_1\le a_2\le\cdots\le a_{14},\ b_1,b'_2\ge 0$ 与 $\frac{19}{6}b_1+\frac{9}{4}b'_2>a'_1+\sum_{j=2}^{14} a_j$。由 $\min(B_1(\mathbf x'^{(k)}),B_2(\mathbf x'^{(k)}))<4\kappa+3$ 知 $B_1(\mathbf a')$ 与 $B_2(\mathbf a')$ 不可能同时为正，而 $B_2(\mathbf a')=a_2-a'_1\ge 0$，故：**若 $3a'_1<b_1$，必有 $a'_1=a_2$**。
- 若 $b_1/3\le b'_2/2$：若 $2a_{10}<b'_2$ 则 $G|_{W_{10}}\equiv 0$，由 $10$ 元三次型的局部零点定理（Lewis [11]、Springer [15]）得公共零点；若 $3a'_1<b_1$ 则 $a'_1=a_2$，于是 $3a_2<b_1$ 且 $2a_2<\frac{2}{3}b_1\le b'_2$，即 $B_3(\mathbf a')>0$ 且 $B_4(\mathbf a')>0$，由子空间 Gauss 引理（$s=2$）得公共零点；否则 $3a'_1\ge b_1$ 且 $2a_{10}\ge b'_2$，得 $a'_1+\sum_{j=2}^{14} a_j\ge 9a'_1+4a_{10}+a_{14}\ge\frac{19}{2}a'_1+\frac{9}{2}a_{10}\ge\frac{19}{6}b_1+\frac{9}{4}b'_2$，矛盾。
- 若 $b'_2/2\le b_1/3$：若 $3a_5<b_1$ 由子空间 Gauss 引理（$s=5$）得公共零点；若 $2a'_1<b'_2$ 则 $3a'_1<\frac{3}{2}b'_2\le b_1$，从而 $a'_1=a_2$，于是 $3a_2<b_1$ 且 $2a_2<b'_2$，由子空间 Gauss 引理（$s=2$）得公共零点；否则 $2a'_1\ge b'_2$ 且 $3a_5\ge b_1$，得 $a'_1+\sum_{j=2}^{14} a_j\ge 4a'_1+9a_5+a_{14}\ge\frac{9}{2}a'_1+\frac{19}{2}a_5\ge\frac{9}{4}b'_2+\frac{19}{6}b_1$，矛盾。$\square$

**命题 2.5**（$\Omega$-约化系统的模 $\pi$ 不变量与系统 Hensel 提升） 设 $(F,G)\in\mathcal O_K[x_1,\dots,x_{14}]^2$（$F$ 三次、$G$ 二次），$(f,g)\in\mathbb F_q[x_1,\dots,x_{14}]^2$ 为其模 $\pi$ 约化。
1. 若 $(F,G)$ 是 $\Omega$-约化的，则 $(f,g)$ 满足
   $$
   h(g)\ge 3,\qquad h(f-lg)\ge 4\quad(\forall\,l\in(\mathbb F_q^{14})^*),\qquad h(f,g)\ge 6. \tag{$\star$}
   $$
2. 若 $(f,g)$ 存在非奇异 $\mathbb F_q$-零点 $x^{(0)}\in\mathbb F_q^{14}\setminus\{0\}$（即 $f(x^{(0)})=g(x^{(0)})=0$ 且 $\operatorname{rank}_{\mathbb F_q}\binom{\nabla f(x^{(0)})}{\nabla g(x^{(0)})}=2$），则存在 $x^*\in\mathcal O_K^{14}$ 满足 $x^*\equiv x^{(0)}\pmod\pi$（从而 $x^*\ne 0$）且 $F(x^*)=G(x^*)=0$。

**证明**：(1) 反证。若 $h(g)\le 2$，按第 2.1 节定义取 $\bar\tau\in\mathrm{GL}_{14}(\mathbb F_q)$ 使 $g(\bar\tau x)\in (x_1,x_2)$，将 $\bar\tau$ 提升为 $\tau_0\in\mathrm{GL}_{14}(\mathcal O_K)$ 并置 $\tau:=\tau_0\operatorname{diag}(\pi,\pi,1,\dots,1)$（$v(\det\tau)=2$），则 $F':=F_\tau,\ G':=\pi^{-1}G_\tau\in\mathcal O_K[x]$ 给出正增益 $\omega_2-2=\frac{1}{4}>0$，与 $\Omega$-约化矛盾。同理，若存在 $l$ 使 $h(f-lg)\le 3$，提升 $l$ 为 $L\in\mathcal O_K[x]$ 并取 $\tau:=\tau_0\operatorname{diag}(\pi,\pi,\pi,1,\dots,1)$，置 $F':=\pi^{-1}(F_\tau-L_\tau G_\tau),\ G':=G_\tau$，增益 $\omega_1-3=\frac{1}{6}>0$，矛盾；若 $h(f,g)\le 5$，取 $\tau:=\tau_0\operatorname{diag}(\pi,\pi,\pi,\pi,\pi,1,\dots,1)$ 与 $F':=\pi^{-1}F_\tau,\ G':=\pi^{-1}G_\tau$，增益 $\omega_1+\omega_2-5=\frac{5}{12}>0$，矛盾。

(2) 置换坐标使 $2\times 2$ 子阵 $J_0:=\frac{\partial(F,G)}{\partial(x_1,x_2)}(x^{(0)})$ 在 $\mathbb F_q$ 上可逆。任取剩余类 $x^{(0)}$ 的一个整提升 $\tilde x^{(0)}=(\tilde x^{(0)}_1,\dots,\tilde x^{(0)}_{14})\in\mathcal O_K^{14}$，固定后 $12$ 个坐标 $x_3=\tilde x^{(0)}_3,\dots,x_{14}=\tilde x^{(0)}_{14}$，记 $\Phi(x_1,x_2):=(F,G)^t\in\mathcal O_K[x_1,x_2]^2$ 及 $J(x_1,x_2):=\frac{\partial(F,G)}{\partial(x_1,x_2)}$。以该整提升的前两坐标 $(x_1^{(0)},x_2^{(0)}):=(\tilde x^{(0)}_1,\tilde x^{(0)}_2)\in\mathcal O_K^2$ 为 Newton 初值，有 $J(x_1^{(0)},x_2^{(0)})\in\mathrm{GL}_2(\mathcal O_K)$ 且 $\Phi(x_1^{(0)},x_2^{(0)})\equiv 0\pmod\pi$。令 $(x_1^{(k+1)},x_2^{(k+1)})^t:=(x_1^{(k)},x_2^{(k)})^t-J(x_1^{(k)},x_2^{(k)})^{-1}\Phi(x_1^{(k)},x_2^{(k)})$，归纳即得 $J(x_1^{(k)},x_2^{(k)})\in\mathrm{GL}_2(\mathcal O_K)$、$\Phi(x_1^{(k)},x_2^{(k)})\equiv 0\pmod{\pi^{2^k}}$ 且 $(x_1^{(k+1)},x_2^{(k+1)})\equiv (x_1^{(k)},x_2^{(k)})\pmod{\pi^{2^k}}$，由 $\mathcal O_K$ 完备性收于 $(x_1^*,x_2^*)\in\mathcal O_K^2$，从而 $x^*:=(x_1^*,x_2^*,\tilde x^{(0)}_3,\dots,\tilde x^{(0)}_{14})\in\mathcal O_K^{14}$ 为所求零点。$\square$

---

## 3 有限域上的非奇异公共零点

本节在有限域上独立证明以下主定理。

**定理 3.1**（有限域非奇异公共零点定理） 设 $\mathbb F_q$ 为特征 $p\ge 5$ 且基数 $q\ge 7$ 的有限域，$f,g\in\mathbb F_q[x_1,\dots,x_m]$ 分别为三次型与二次型，满足 $m=o(f,g)$ 及条件 $(\star)$：
$$
h(g)\ge 3,\qquad h(f-lg)\ge 4\quad(\forall\,l\in(\mathbb F_q^m)^*),\qquad h(f,g)\ge 6.
$$
则 $(f,g)$ 必存在非奇异 $\mathbb F_q$-零点 $e\in\mathbb F_q^m\setminus\{0\}$（即 $f(e)=g(e)=0$ 且 $\nabla f(e),\nabla g(e)$ 线性无关）。

在展开分步引理之前，先由 $(\star)$ 立即推出定理 3.1 入口处的两条基本维数界（使定理 3.1 完全可独立引用）：
- **$m\ge 7$**：由 $m=o(f,g)\ge h(f,g)\ge 6>3+2$，且齐次系统 $(f,g)$ 含原点从而公共零点集非空，根据 Warning 数量下界定理（Warning [17]；见 Schmidt [13, Theorem 1E, p. 137] 与 Zahid [19, 作者稿 v1 第 11 页引理 5]），其在 $\mathbb F_q^m$ 中的公共仿射零点数满足 $N(f,g)\ge q^{m-5}\ge q>1$，故存在非零公共零点 $e_0\in\mathbb F_q^m\setminus\{0\}$。在一维子空间 $W_0=\mathbb F_q e_0$ 上 $f|_{W_0}\equiv 0,\ g|_{W_0}\equiv 0$，从而 $6\le h(f,g)\le\operatorname{codim}(W_0)=m-1$，即 $m\ge 7$。
- **$\operatorname{rank}(g)\ge 4$**：记 $b:=\operatorname{rank}(g)$。由 $b=o(g)\ge h(g)\ge 3$ 知 $g$ 的非退化部分为 $b\ge 3$ 元齐次二次型（含原点故零点集非空）。因 $b\ge 3>2$，由 Warning 定理存在非退化子空间中的非零各向同性向量 $v$，从而 $g$ 在余维数为 $b-1$ 的子空间 $\ker(g)\oplus\mathbb F_q v$ 上恒为零，故 $3\le h(g)\le b-1$，即 $\operatorname{rank}(g)\ge 4$。

以下按 $b=\operatorname{rank}(g)=4$ 与 $b\ge 5$ 两分支完成定理 3.1 的证明。先建立所需的代数与低亏格曲线基础工具。

---

### 3.1 整除引理、低亏格曲线点数界与三次型避超平面定理

本小节将多次使用多项式仿射零点上界（Schwartz–Zippel 引理；Schmidt [13, Lemma 3A, p. 147]，亦见 Zahid [19, 作者稿 v1 第 11 页引理 6]）：设 $P\in\mathbb F_q[x_1,\dots,x_s]$ 为总次数 $d\ge 1$ 的非零多项式，则 $P$ 在 $\mathbb F_q^s$ 中的零点数至多为 $d q^{s-1}$；特别地，当 $d<q$ 时存在 $a\in\mathbb F_q^s$ 使 $P(a)\ne 0$。

**引理 3.2**（秩 $\ge 3$ 二次型的整除引理） 设 $q\ge 5$ 为奇素数幂，$g(z_1,\dots,z_r)\in\mathbb F_q[z]$ 为秩 $r\ge 3$ 的非退化二次型，$P(y_1,\dots,y_s,z_1,\dots,z_r)\in\mathbb F_q[y,z]$ 为次数 $d\in\{2,3\}$ 的齐次多项式，且 $q>2d$（即 $d=2$ 时 $q\ge 5$；$d=3$ 时 $q\ge 7$）。若对一切满足 $g(z)=0,\ z\ne 0$ 的 $(y,z)\in\mathbb F_q^{s+r}$ 均有 $P(y,z)=0$，则在 $\mathbb F_q[y,z]$ 中 $g(z)\mid P(y,z)$。

**证明**：因 $r\ge 3$ 且 $q$ 为奇数，$g$ 在 $\mathbb F_q^r$ 上各向同性，换基写 $g(z)=z_1z_2+q_0(z')$，其中 $z'=(z_3,\dots,z_r)$ 且 $q_0\not\equiv 0$。在 $P$ 中反复代换 $z_1z_2=g(z)-q_0(z')$ 消去全部 $z_1z_2$ 混合项，得
$$
P(y,z) = Q(y,z)g(z) + R_0(y,z') + \sum_{j=1}^d z_1^j A_j(y,z') + \sum_{k=1}^d z_2^k B_k(y,z'),
$$
其中 $R_0,A_j,B_k\in\mathbb F_q[y,z']$ 分别齐次，次数为 $d,\ d-j,\ d-k$。代入 $z_2=1,\ z_1=-q_0(z')$（对任意 $(y,z')\in\mathbb F_q^{s+r-2}$ 均有 $g(z)=0,\ z\ne 0$），得总次数 $\le 2d<q$ 的多项式
$$
\sum_{k=1}^d B_k(y,z') + R_0(y,z') + \sum_{j=1}^d (-1)^j q_0(z')^j A_j(y,z')
$$
在 $\mathbb F_q^{s+r-2}$ 上处处为零，由 Schmidt [13, Lemma 3A] 知其恒为零。由于各项关于 $(y,z')$ 的齐次次数分别取遍 $0,1,\dots,2d$，两两严格相异，故全部 $B_k,R_0$ 与 $q_0(z')^j A_j$ 均恒为零；又 $q_0\not\equiv 0$ 且 $\mathbb F_q[y,z']$ 为整环，得全部 $A_j\equiv 0$，即 $g(z)\mid P(y,z)$。$\square$

**引理 3.3**（低亏格曲线的非奇异仿射点数下界）
1. **光滑仿射二次曲线**（奇素数幂 $q\ge 3$）：设 $A,B,C,D\in\mathbb F_q$ 满足 $AB\ne 0$ 且 $C^2-4BD\ne 0$，则 $Ax^2+By^2+Cy+D=0$ 在 $\mathbb F_q^2$ 中恰有 $q-\chi(-AB)\ge q-1$ 个非奇异点（$\chi$ 为 $\mathbb F_q^\times$ 上的二次特征）。
2. **绝对不可约射影平面三次曲线**（素数幂 $q\ge 5$）：设 $C\subset\mathbb P^2_{\mathbb F_q}$ 为 $\mathbb F_q$ 上绝对不可约平面三次曲线，则其非奇异 $\mathbb F_q$-射影点数至少为 $q+1-\lfloor 2\sqrt q\rfloor$（$q\ge 5$ 时 $\ge 2$；$q\ge 7$ 时 $\ge 3$）。
3. **三次 Weierstrass 曲线**（奇素数幂 $q\ge 5$）：设 $P_3(t)=a_3 t^3+a_2 t^2+a_1 t+a_0\in\mathbb F_q[t]$ 满足 $a_3\ne 0$，则 $Y^2=P_3(t)$ 在 $\mathbb F_q^2$ 中至少有 $q-\lfloor 2\sqrt q\rfloor$ 个非奇异仿射点（满足 $Y\ne 0$ 或 $P_3'(t)\ne 0$；$q\ge 5$ 时 $\ge 1$，$q\ge 7$ 时 $\ge 2$）。
4. **首项为平方的四次超椭圆曲线**（奇素数幂 $q\ge 7$）：设 $P_4(t)=a^2 t^4+b t^3+c t^2+d t+e\in\mathbb F_q[t]$ 满足 $a\in\mathbb F_q^\times$，则 $Y^2=P_4(t)$ 在 $\mathbb F_q^2$ 中至少有 $q-1-\lfloor 2\sqrt q\rfloor\ge 1$ 个非奇异仿射点（满足 $Y\ne 0$ 或 $P_4'(t)\ne 0$）。

**证明**：(1) 配方令 $\tilde y:=y+\frac{C}{2B}$ 得 $Ax^2+B\tilde y^2=E$，其中 $E=\frac{C^2-4BD}{4B}\ne 0$。其射影闭包光滑且由 Warning 定理有 $\mathbb F_q$-点，故同构于 $\mathbb P^1_{\mathbb F_q}$，含 $q+1$ 个 $\mathbb F_q$-点；无穷远线占 $1+\chi(-AB)\in\{0,2\}$ 个，余下 $q-\chi(-AB)\ge q-1$ 个仿射点均满足 $(2Ax,2B\tilde y)\ne(0,0)$。

(2) 若 $C$ 光滑，则 $C$ 是 $\mathbb F_q$ 上光滑几何不可约亏格 $1$ 射影曲线；由一般光滑亏格 $1$ 曲线的 Hasse–Weil 定理（Weil [18]），无需预先取得有理点即得 $\#C(\mathbb F_q)\ge q+1-\lfloor 2\sqrt q\rfloor$ 且全部非奇异（亦可利用 $C$ 为其几何连通代数群 Jacobian 的主齐性空间，由 Lang 定理 [10] 得 $C(\mathbb F_q)\ne\emptyset$ 从而同构于椭圆曲线，再援引 Hasse [9]）。若 $C$ 奇异，因平面三次曲线算术亏格为 $1$，$C$ 在 $\overline{\mathbb F}_q$ 上恰有一个奇点（必为 Frobenius 不动点，即 $\mathbb F_q$-有理点），由正规化 $\mathbb P^1\to C$ 知非奇异 $\mathbb F_q$-点数依次为 $q$（尖点）、$q-1$（分裂节点）或 $q+1$（非分裂节点）；对一切 $q\ge 5$ 有 $\lfloor 2\sqrt q\rfloor\ge 4>2$，故 $q-1\ge q+1-\lfloor 2\sqrt q\rfloor$。

(3) 若 $P_3$ 在 $\overline{\mathbb F}_q$ 上无重根，其射影闭包在无穷远处具显式 $\mathbb F_q$-有理点 $[0:1:0]$，故本身为椭圆曲线，由 Hasse 定理 [9] 得非奇异仿射点数 $\ge(q+1-\lfloor 2\sqrt q\rfloor)-1=q-\lfloor 2\sqrt q\rfloor$。若 $P_3(t)=a_3(t-r_1)^2(t-r_2)$（$r_1\ne r_2$，因重数相异均在 $\mathbb F_q$ 中），对每个使 $t:=r_2+s^2/a_3\ne r_1$ 的 $s\in\mathbb F_q$（至少 $q-2$ 个）取 $Y:=(t-r_1)s$，由 $s=Y/(t-r_1)$ 知各点互异，且 $s\ne 0\Rightarrow Y\ne 0$、$s=0\Rightarrow P_3'(r_2)=a_3(r_2-r_1)^2\ne 0$，得 $\ge q-2\ge q-\lfloor 2\sqrt q\rfloor$ 个非奇异点。若 $P_3(t)=a_3(t-r_1)^3$（$r_1\in\mathbb F_q$），对 $u\in\mathbb F_q^\times$ 取 $t:=r_1+a_3 u^2,\ Y:=a_3^2 u^3\ne 0$，由 $u=Y/(a_3(t-r_1))$ 知恰得 $q-1\ge q-\lfloor 2\sqrt q\rfloor$ 个非奇异点。

(4) 穷尽 $P_4(t)$ 在 $\overline{\mathbb F}_q$ 中的全部重根型：
- $P_4$ 无重根：其光滑射影模型亏格为 $1$，且因首项为平方 $a^2$，在加权射影空间 $\mathbb P(1,2,1)$ 的无穷远处恰有两个显式 $\mathbb F_q$-有理点 $[1:\pm a:0]$，故为椭圆曲线；由 Hasse 定理 [9] 得仿射点数 $\ge (q+1-\lfloor 2\sqrt q\rfloor)-2=q-1-\lfloor 2\sqrt q\rfloor\ge 1$（$q=7$ 时为 $7-1-5=1$；$q\ge 8$ 时 $\ge 2$）且全部非奇异。
- $P_4$ 为四重根或两个二重根（共轭或均在 $\mathbb F_q$ 中）：由 Galois 不变性与首项为 $a^2$ 知 $P_4(t)=(aB(t))^2$，其中 $B\in\mathbb F_q[t]$ 首一二次。至少 $q-2\ge 5$ 个 $t\in\mathbb F_q$ 使 $B(t)\ne 0$，取 $Y=aB(t)\ne 0$ 即得非奇异点。
- $P_4(t)=a^2(t-r)^2 Q(t)$（$r\in\mathbb F_q$，$Q\in\mathbb F_q[t]$ 首一二次无重根且 $Q(r)\ne 0$）：由 (1)，光滑二次曲线 $s^2=Q(t)$ 有 $\ge q-1$ 个仿射点，扣去至多 $2$ 个 $t=r$ 点，对余下 $\ge q-3\ge q-1-\lfloor 2\sqrt q\rfloor$ 个点置 $Y:=a(t-r)s$，由 $s=Y/(a(t-r))$ 知互异，且 $s\ne 0\Rightarrow Y\ne 0$、$s=0\Rightarrow P_4'(t)=a^2(t-r)^2 Q'(t)\ne 0$。
- $P_4(t)=a^2(t-r_1)^3(t-r_2)$（$r_1\ne r_2\in\mathbb F_q$）：对每个 $u\in\mathbb F_q\setminus\{0,1,-1\}$（$q-3$ 个）置 $t:=(r_1 u^2-r_2)/(u^2-1)$ 与 $Y:=a(t-r_1)^2 u\ne 0$，则 $t-r_2=u^2(t-r_1)$，由 $u=Y/(a(t-r_1)^2)$ 知得 $q-3\ge q-1-\lfloor 2\sqrt q\rfloor$ 个非奇异点。$\square$

Lewis 与 Schuur [12, 第 299 页定理 3] 已陈述了有限域 $\mathbb F_q$（$q\ge 5$）上阶至少为 $4$ 的非退化三次型存在避开给定超平面的非奇异零点。下面在奇素数幂 $q\ge 7$ 的范围内给出不依赖 [12] 证明的完整论证。

**定理 3.4**（非退化三次型的避超平面非奇异零点定理） 设 $q\ge 7$ 为奇素数幂，$F(x_1,\dots,x_r)\in\mathbb F_q[x_1,\dots,x_r]$ 为非退化三次型（即 $o(F)=r\ge 4$）。则存在 $a=(a_1,\dots,a_r)\in\mathbb F_q^r$ 满足 $F(a)=0$、$\nabla F(a)\ne 0$ 且 $a_1\ne 0$。

**证明**：先证任意有限域上非退化三次型 $F$（$o(F)=r\ge 4$）必存在非奇异零点（见 Zahid [19, 作者稿 v1 第 14 页引理 9]）：由 Warning 定理（齐次三次型含原点且 $r\ge 4>3$）取非平凡零点 $v$，换基使 $v=e_1$ 并写 $F(y)=y_1^2 G_1(y')+y_1 G_2(y')+G_3(y')$。若 $G_1\not\equiv 0$，则 $\nabla F(e_1)=(0,\nabla G_1)\ne 0$；若 $G_1\equiv 0$，由 $o(F)=r$ 知 $G_2\not\equiv 0$，取 $y'^*$ 使 $G_2(y'^*)\ne 0$ 并令 $y_1^*:=-G_3(y'^*)/G_2(y'^*)$ 即得 $\partial_{y_1}F=G_2(y'^*)\ne 0$。

现记 $\delta:=\deg_{x_1}F\in\{1,2,3\}$（因 $o(F)=r$ 故 $\delta\ge 1$），记 $x'=(x_2,\dots,x_r)$。
- **$\delta=1$**：写 $F=x_1 F_2(x')+F_3(x')$（$F_2\not\equiv 0$）。若 $F_3\equiv 0$，则由 $o(F)=r$ 知 $\operatorname{rank}(F_2)=o(F_2)=r-1\ge 3$，取 $F_2$ 的非零零点 $x'^*$（因 $F_2$ 非退化且奇特征，自动 $\nabla F_2(x'^*)\ne 0$），置 $a=(1,x'^*)$ 即得 $\nabla F(a)=(0,\nabla F_2(x'^*))\ne 0$。若 $F_3\not\equiv 0$，因 $\deg(F_2 F_3)=5<7\le q$，取 $x'^*$ 使 $F_2(x'^*)F_3(x'^*)\ne 0$，置 $a_1:=-F_3(x'^*)/F_2(x'^*)\ne 0$ 得 $\partial_{x_1}F(a)=F_2(x'^*)\ne 0$。
- **$\delta=2$**：写 $F=x_1^2 F_1(x')+x_1 F_2(x')+F_3(x')$（$F_1\not\equiv 0$），则 $e_1=(1,0,\dots,0)$ 满足 $F(e_1)=0$、$\nabla F(e_1)=(0,\nabla F_1)\ne 0$。
- **$\delta=3$**：取 $F$ 的非奇异零点 $u$。若 $u_1\ne 0$ 则完毕；否则 $u_1=0$，仅在 $(x_2,\dots,x_r)$ 上作可逆线性变换使 $u=e_2$，记 $w=(x_3,\dots,x_r)$（$r-2\ge 2$ 元），得
  $$
  F(x_1,x_2,w) = x_2^2 L_1(x_1,w) + x_2 Q_2(x_1,w) + C_3(x_1,w),
  $$
  其中 $L_1(x_1,w)=\alpha x_1+L_1'(w)\not\equiv 0$（由 $\nabla F(e_2)\ne 0$）且 $C_3(1,0)\ne 0$（由 $\delta=3$）。穷尽三类：

  **子类 (a)：$L_1'(w)\not\equiv 0$ 且 $L_1\nmid Q_2$。** 因 $L_1'\not\equiv 0$，仿射线性型 $L_1(1,w)$ 不整除 $Q_2(1,w)$，故 $Q_2(1,w)$ 在仿射超平面 $H_1=\{w:L_1(1,w)=0\}\cong\mathbb F_q^{r-3}$ 上不恒为零且次数 $\le 2<q$。取 $w^*\in H_1$ 使 $Q_2(1,w^*)\ne 0$，令 $x_2^*:=-C_3(1,w^*)/Q_2(1,w^*)$ 得 $F(1,x_2^*,w^*)=0$ 且 $\partial_{x_2}F=Q_2(1,w^*)\ne 0$。

  **子类 (b)：$L_1'(w)\not\equiv 0$ 且 $L_1\mid Q_2$。** 写 $Q_2=L_1 M$（$M$ 齐次线性），作保持 $x_1$ 的可逆变换 $x_2\mapsto x_2-\frac{1}{2}M(x_1,w)$ 得 $F(x_1,x_2,w)=L_1(x_1,w)x_2^2+\tilde C_3(x_1,w)$。

  - *子情形 (b1)：$L_1\mid\tilde C_3$*。写 $F=L_1(x_1,w)(x_2^2+\tilde Q(x_1,w))$。若 $\operatorname{rank}(\tilde Q)\le 1$，则 $F$ 仅依赖至多 $3$ 个线性型，与 $o(F)=r\ge 4$ 矛盾，故 $\operatorname{rank}(\tilde Q)\ge 2$。
    - 若 $\tilde Q(0,w)\equiv 0$，则 $\tilde Q(x_1,w)=x_1(\beta x_1+M'(w))$ 且 $M'\not\equiv 0$。当 $L_1',M'$ 线性无关时，解 $L_1(1,w^*)=1,\ M'(w^*)=-1-\beta$ 并取 $x_2^*=1$ 得 $\partial_{x_2}F=2\ne 0$；当 $L_1'=\kappa M'$（$\kappa\ne 0$）时，$L_1(1,w)=0$ 至多禁掉 $1$ 个 $M'(w)$ 值，而 $-x_2^2-\beta$（$x_2\in\mathbb F_q^\times$）取 $\frac{q-1}{2}\ge 3$ 个互异值，任择其一解出 $w^*$ 即得 $L_1(1,w^*)\ne 0$ 与 $\partial_{x_2}F=2L_1(1,w^*)x_2^*\ne 0$。
    - 若 $\tilde Q(0,w)\not\equiv 0$，取 $v\in\mathbb F_q^{r-2}$ 使 $a:=-\tilde Q(0,v)\ne 0$。在直线 $w(t)=w_0+tv$ 上写 $-\tilde Q(1,w_0+tv)=at^2+b(w_0)t+c(w_0)$，记判别式 $D_v(w_0):=b(w_0)^2-4ac(w_0)$（次数 $\le 2$）。将 $(0,v)$ 补足为关于 $M_{\tilde Q}$ 正交的分解 $\mathbb F_q^{r-1}=\mathbb F_q(0,v)\oplus (0,v)^\perp$，在其上 $-\tilde Q=at^2+\tilde Q_1(\mathbf s)$，则 $D_v(w_0)=-4a\tilde Q_1(\mathbf s_0)$（$\mathbf s_0$ 遍取仿射超平面 $\{x_1=1\}\cap(0,v)^\perp$）；由 $\operatorname{rank}(\tilde Q)\ge 2$ 知 $\tilde Q_1\not\equiv 0$，故 $D_v(w_0)\not\equiv 0$。因 $\deg(L_1(1,w_0)D_v(w_0))\le 3<q$，取 $w_0$ 使 $L_1(1,w_0)D_v(w_0)\ne 0$。由引理 3.3(1)，光滑二次曲线 $x_2^2=at^2+b(w_0)t+c(w_0)$ 至少有 $q-1$ 个仿射点，扣去至多 $2$ 个 $x_2=0$ 点与至多 $2$ 个 $L_1(1,w_0+tv)=0$ 点（因 $L_1(1,w_0)\ne 0$，方程 $L_1(1,w_0)+tL_1'(v)=0$ 至多有 $1$ 个 $t$ 根），余 $\ge q-5\ge 2$ 个点 $(x_2^*,t^*)$ 满足 $L_1(1,w_0+t^*v)\ne 0$ 且 $\partial_{x_2}F=2L_1(1,w_0+t^*v)x_2^*\ne 0$。

  - *子情形 (b2)：$L_1\nmid\tilde C_3$*。
    1. 若存在 $v\in\ker(L_1')\setminus\{0\}$ 使 $\tilde C_3(0,v)\ne 0$：因 $L_1'\not\equiv 0$，取 $w_0$ 使 $L_1(1,w_0)=1$。在直线 $w=w_0+tv$ 上 $L_1(1,w_0+tv)=1$，方程 $F(1,x_2,w_0+tv)=x_2^2+\tilde C_3(1,w_0+tv)=0$ 为三次 Weierstrass 曲线（$t^3$ 首项 $\tilde C_3(0,v)\ne 0$）。由引理 3.3(3) 得非奇异仿射点 $(x_2^*,t^*)$，满足 $\partial_{x_2}F=2x_2^*$ 与 $\partial_t F=\partial_t\tilde C_3(1,w_0+tv)|_{t=t^*}$ 不全为零。
    2. 否则对一切 $v\in\ker(L_1')$ 均有 $\tilde C_3(0,v)=0$。在 $w$-空间选基使 $L_1'(w)=u$ 并记 $w=(u,z)$（$z\in\mathbb F_q^{r-3},\ r-3\ge 1$），再作**保持 $x_1$ 不变的可逆线性变换** $U:=L_1(x_1,w)=\alpha x_1+u$（逆变换 $u=U-\alpha x_1$）。在坐标系 $(x_1,x_2,U,z)$ 中，$x_1=U=0\iff x_1=u=0$，故齐次三次型 $\tilde C_3(0,0,z)$ 在 $\mathbb F_q^{r-3}$ 上处处为零；因 $q\ge 7>3$，作为多项式 $\tilde C_3(0,0,z)\equiv 0$（无纯 $z^3$ 项）。按 $z$ 的次数展开 $\tilde C_3(x_1,U,z)$，得保留全部混合项的精确标准型：
       $$
       F(x_1,x_2,U,z) = U x_2^2 + \big(U Q_a(z) + x_1 Q_b(z)\big) + \big(U^2 L_1^*(z) + U x_1 L_2^*(z) + x_1^2 L_3^*(z)\big) + C_0(x_1,U),
       $$
       其中 $Q_a,Q_b$ 为 $z$ 上齐次二次型，$L_1^*,L_2^*,L_3^*$ 为 $z$ 上线性型，$C_0$ 为 $(x_1,U)$ 上齐次三次型。记 $c_0:=C_0(1,0)$。条件 $L_1\nmid\tilde C_3$ 即 $U\nmid\tilde C_3$，等价于
       $$
       \tilde C_3(x_1,0,z) = x_1 Q_b(z) + x_1^2 L_3^*(z) + c_0 x_1^3 \not\equiv 0. \tag{b2-$\star$}
       $$
       对 $\lambda\in\mathbb F_q^\times$，令 $x_1=1,\ U=\lambda$，置 $B_\lambda(z):=\lambda^2 L_1^*(z)+\lambda L_2^*(z)+L_3^*(z)$ 与 $D(\lambda):=C_0(1,\lambda)$（$\deg D\le 3,\ D(0)=c_0$），则
       $$
       F(1,x_2,\lambda,z) = \lambda x_2^2 + \big(\lambda Q_a(z)+Q_b(z)\big) + B_\lambda(z) + D(\lambda).
       $$
       按 $(Q_a,Q_b)$ 穷尽三种情况：
       - *情况 1：$Q_a\equiv 0$ 且 $Q_b\equiv 0$*。若 $L_1^*=L_2^*=L_3^*\equiv 0$，则 $F$ 仅含 $(x_1,x_2,U)$ 三变元，与 $o(F)=r\ge 4$ 矛盾。故 $B_\lambda(z)$ 的坐标系数关于 $\lambda$ 不全为零（次数 $\le 2$），至多 $2$ 个 $\lambda\in\mathbb F_q^\times$ 使 $B_\lambda\equiv 0$。因 $|\mathbb F_q^\times|=q-1\ge 6>2$，取 $\lambda\in\mathbb F_q^\times$ 使 $B_\lambda(z)\not\equiv 0$，置 $x_2^*=1$ 并线性解 $B_\lambda(z^*)=-\lambda-D(\lambda)$，得 $\partial_{x_2}F=2\lambda\ne 0$。
       - *情况 2：$Q_b\not\equiv 0$*。取 $v\in\mathbb F_q^{r-3}$ 使 $c_0^*:=Q_b(v)\ne 0$，记 $c_1^*:=Q_a(v)$、$b(\lambda):=B_\lambda(v)$。先证存在 $\lambda\in\mathbb F_q^\times$ 使 $c_1^*\lambda+c_0^*\ne 0$ 且 $-\lambda(c_1^*\lambda+c_0^*)\in(\mathbb F_q^\times)^2$：若 $c_1^*=0$，则 $-\lambda c_0^*$ 遍取 $\mathbb F_q^\times$，有 $\frac{q-1}{2}\ge 3$ 个解；若 $c_1^*\ne 0$，曲线 $Y^2+c_1^*\lambda^2+c_0^*\lambda=0$ 满足引理 3.3(1)（判别式 $(c_0^*)^2\ne 0$），故有 $\ge q-1$ 个仿射点，扣去至多 $2$ 个 $Y=0$ 点即得 $Y\ne 0$ 的解 $(Y,\lambda)$。固定此 $\lambda$ 使 $-\lambda(c_1^*\lambda+c_0^*)=s^2$（$s\in\mathbb F_q^\times$），限制 $z=tv$ 得
         $$
         F(1,x_2,\lambda,tv) = \lambda x_2^2 + (c_1^*\lambda+c_0^*)t^2 + b(\lambda)t + D(\lambda) = 0.
         $$
         记 $\Delta_v(\lambda):=b(\lambda)^2-4(c_1^*\lambda+c_0^*)D(\lambda)$。若 $\Delta_v(\lambda)\ne 0$，由引理 3.3(1) 得 $\ge q-1\ge 6$ 个非奇异仿射点 $(x_2^*,t^*)$；若 $\Delta_v(\lambda)=0$，则方程化为 $\lambda x_2^2+(c_1^*\lambda+c_0^*)(t+\frac{b(\lambda)}{2(c_1^*\lambda+c_0^*)})^2=0$，直接取 $x_2^*=1,\ t^*=\frac{2s-b(\lambda)}{2(c_1^*\lambda+c_0^*)}$ 即得 $F(1,x_2^*,\lambda,t^*v)=0$ 且 $\partial_{x_2}F=2\lambda\ne 0$。
       - *情况 3：$Q_b\equiv 0$ 且 $Q_a\not\equiv 0$*。对每个满足 $c_1^*:=Q_a(v)\ne 0$ 的 $v\in\mathbb F_q^{r-3}$，限制 $z=tv$ 得 $F(1,x_2,\lambda,tv)=\lambda x_2^2+c_1^*\lambda t^2+b(\lambda)t+D(\lambda)$（$b(\lambda):=B_\lambda(v)=b_2\lambda^2+b_1\lambda+b_0$，其中 $b_0=L_3^*(v)$），定义无分母多项式判别式
         $$
         \Delta_v(\lambda) := b(\lambda)^2 - 4c_1^*\lambda D(\lambda) \in \mathbb F_q[\lambda],
         $$
         其次数 $\deg\Delta_v\le 4$。断言必存在 $v$（满足 $Q_a(v)\ne 0$）使 $\Delta_v(\lambda)\not\equiv 0$：否则对一切使 $Q_a(v)\ne 0$ 的 $v$，恒等式 $\Delta_v(\lambda)\equiv 0$ 的 $\lambda^0$ 系数给出 $b_0^2=L_3^*(v)^2=0\Rightarrow L_3^*(v)=0$；代回知 $b(\lambda)^2$ 仅含 $\lambda^{\ge 2}$ 项，再比较 $\lambda^1$ 系数得 $-4c_1^*c_0=0\Rightarrow c_0=0$。于是齐次三次多项式 $Q_a(z)L_3^*(z)$ 在 $\mathbb F_q^{r-3}$ 上处处为零（$\deg=3<7\le q$），故 $Q_a(z)L_3^*(z)\equiv 0$，结合 $Q_a\not\equiv 0$ 迫得 $L_3^*\equiv 0$；连同 $Q_b\equiv 0$ 与 $c_0=0$，与 (b2-$\star$) 矛盾。取定使 $Q_a(v)\ne 0$ 且 $\Delta_v(\lambda)\not\equiv 0$ 的 $v$，因 $\deg\Delta_v\le 4<6\le q-1=|\mathbb F_q^\times|$，必存在 $\lambda\in\mathbb F_q^\times$ 使 $\Delta_v(\lambda)\ne 0$；由引理 3.3(1)，光滑二次曲线 $\lambda x_2^2+c_1^*\lambda t^2+b(\lambda)t+D(\lambda)=0$ 至少有 $q-1\ge 6$ 个非奇异仿射点 $(x_2^*,t^*)$，从而给出 $F$ 在 $x_1=1$ 处的非奇异零点。

  **子类 (c)：$L_1'(w)\equiv 0$，即 $L_1(x_1,w)=\alpha x_1$（$\alpha\in\mathbb F_q^\times$）。** 写 $Q_2(x_1,w)=Q_2(0,w)+x_1 M(x_1,w)$（$M$ 齐次线性），作保 $x_1$ 变换 $x_2\mapsto x_2-\frac{1}{2\alpha}M(x_1,w)$ 得 $F(x_1,x_2,w)=\alpha x_1 x_2^2+x_2 Q_2(0,w)+\tilde C_3(x_1,w)$。于 $x_1=1$ 配方得
  $$
  4\alpha F(1,x_2,w) = \big(2\alpha x_2 + Q_2(0,w)\big)^2 - \Delta(w),\qquad \Delta(w):=Q_2(0,w)^2-4\alpha\tilde C_3(1,w).
  $$
  分三情形：
  - 若 $Q_2(0,w)\equiv 0$ 且 $\tilde C_3(0,w)\not\equiv 0$：取 $v$ 使 $\tilde C_3(0,v)\ne 0$，限制 $w=tv$ 得 $4\alpha F(1,x_2,tv)=(2\alpha x_2)^2-D(t)$，其中 $D(t):=-4\alpha\tilde C_3(1,tv)$ 恰为三次多项式；由引理 3.3(3) 取非奇异仿射点 $(Y^*,t^*)$ 并令 $x_2^*:=Y^*/(2\alpha)$，则 $\partial_{x_2}F=Y^*$ 与 $-4\alpha\,\partial_t F(1,x_2^*,tv)|_{t=t^*}=D'(t^*)$ 不全为零。
  - 若 $Q_2(0,w)\equiv 0$ 且 $\tilde C_3(0,w)\equiv 0$：则 $F=x_1(\alpha x_2^2+\tilde Q(x_1,w))$，由 $o(F)=r\ge 4$ 得 $\operatorname{rank}(\tilde Q)\ge 2$。若 $\tilde Q(0,w)\equiv 0$ 则 $\tilde Q=x_1(\beta x_1+M'(w))$（$M'\not\equiv 0$），取 $x_2^*=1$ 并线性解 $M'(w^*)=-\alpha-\beta$ 得 $\partial_{x_2}F=2\alpha\ne 0$；若 $\tilde Q(0,w)\not\equiv 0$，同子情形 (b1) 取 $v,w_0$ 使 $D_v(w_0)\ne 0$，由引理 3.3(1) 直接得 $\alpha x_2^2=-\tilde Q(1,w_0+tv)$ 的非奇异仿射点（此时 $x_1=1$ 恒非零，无需避开 $x_2=0$）。
  - 若 $Q_2(0,w)\not\equiv 0$：取 $v$ 使 $Q_2(0,v)\ne 0$。限制 $w=tv$，记 $A(t):=Q_2(0,tv)=Q_2(0,v)t^2$ 与 $D(t):=\Delta(tv)=Q_2(0,v)^2 t^4-4\alpha\tilde C_3(1,tv)$（首项为非零平方）。由引理 3.3(4)（$q\ge 7$）得 $Y^2=D(t)$ 的非奇异仿射点 $(Y^*,t^*)$，令 $x_2^*:=(Y^*-A(t^*))/(2\alpha)$，则 $Y^*=2\alpha x_2^*+A(t^*)$ 且 $F(1,x_2^*,t^*v)=0$。由恒等式 $4\alpha F(1,x_2,tv)=(2\alpha x_2+A(t))^2-D(t)$ 对 $x_2$ 求导及固定 $x_2$ 对 $t$ 求导，分别得
    $$
    \partial_{x_2}F(1,x_2^*,t^*v)=Y^*,\qquad
    -4\alpha\,\partial_t F(1,x_2^*,tv)\big|_{t=t^*} = D'(t^*)-2Y^*A'(t^*).
    $$
    若 $Y^*\ne 0$，则 $\partial_{x_2}F\ne 0$；若 $Y^*=0$，由 $(Y^*,t^*)$ 非奇异知 $D'(t^*)\ne 0$，代入上式得 $-4\alpha\,\partial_t F=D'(t^*)\ne 0$。两种情形均得 $(1,x_2^*,t^*v)$ 为 $F$ 的非奇异零点。$\square$

**注 3.5**（$q=7$ 处的阶数门槛与平面切片边界） 定理 3.4 中的阶数条件 $o(F)\ge 4$ 在 $q=7$ 上不能放宽至 $o(F)=3$：三元光滑三次型 $F(x_1,x_2,x_3)=x_3 x_1^2+2x_2^3-x_3^3\in\mathbb F_7[x_1,x_2,x_3]$（三个偏导 $2x_1x_3,6x_2^2,x_1^2-3x_3^2$ 无公共非零解）满足 $F(1,0,0)=0$ 且 $x_2\nmid F$，但在 $x_2\ne 0$ 上无 $\mathbb F_7$-零点——置 $x_2=1,\ x_3=t$ 得 $tx_1^2=t^3-2$，故 $t\ne 0$ 时 $3(tx_1)^2\equiv t+3t^4\pmod 7$，而 $t=1,2,3,4,5,6$ 时 $t+3t^4$ 依次取值 $4,1,1,2,4,2$（全为 $\mathbb F_7^\times$ 中的平方元，与非平方 $3$ 矛盾）。这也同时给出非首平方四次曲线 $Y^2=t+3t^4$ 在 $\mathbb F_7^2$ 上恰有 $1+2\times 6=13=2q-1$ 个仿射点，说明非平方首项对应 $0$ 个而非 $2$ 个有理无穷远点。就 Lewis 与 Schuur [12]（DOI: `https://doi.org/10.1515/crll.1973.262-263.293`）而言，上述三元例仅涉及原刊第 295 页定理 2 在 $q=7$ 的端点及第 298 页 case (c)（哥廷根 GDZ 扫描件：`https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0262_0263:00000306/full/1300,/0/default.jpg`），不构成对原刊第 299 页定理 3（阶至少为 $4$）的否定；本文定理 3.4 在奇 $q\ge 7$ 上独立给出证明，不依赖 [12]。此外，在 $\mathbb F_7$ 上令 $S(A,B,C):=A^2B+2AB^2+4B^3-C^3$，并作坐标轮换得
$$
T(X,Y,Z) := S(Y,Z,X) = -X^3 + Y^2 Z + 2 Y Z^2 + 4 Z^3 \equiv -X^3 + (Y+Z)^2 Z + 3 Z^3 \pmod 7.
$$
$T$ 满足 Zahid [19, 作者稿 arXiv:1001.1055v1 第 14–15 页引理 10] 中切片 $cX^3+Y^2 u(X,Z)+Yv(X,Z)+w(X,Z)+dZ^3$ 的全部具体条件（$c=-1\ne 0,\ d=4\ne 0,\ u(X,Z)=Z$ 故 $u(X,1)=1\ne 0,\ v(X,Z)=2Z^2,\ w=0$），且其梯度 $\nabla T=(4X^2,\ 2Z(Y+Z),\ Y^2+4YZ+5Z^2)$ 在 $\overline{\mathbb F}_7^3$ 上仅在原点为零，故 $T=0$ 光滑且绝对不可约；但置 $X=1$ 后 $Z=0$ 无解，$Z\ne 0$ 时 $((Y+Z)/Z)^2\equiv 4+Z^{-3}\in\{5,3\}\pmod 7$ 均非平方，因此 $T$ 无 $X\ne 0$ 的 $\mathbb F_7$-零点（三个 $\mathbb F_7$-射影点 $[0:1:0],[0:1:1],[0:4:1]$ 全在 $X=0$ 上）。这一现象仅限于 [19] 作者稿 arXiv:1001.1055v1 第 14–15 页引理 10 的 $q=7$ 切片论证（不扩大至未核刊本细节或该文的大域主定理），亦说明在 $q=7$ 上需改用第 3.2–3.4 节的几何方法。

---

### 3.2 全各向同性子空间原理与 Step 2 约化引理

**引理 3.6**（全各向同性子空间非奇异原理） 设 $\operatorname{char}(\mathbb F_q)\ne 2$，$W\subset\mathbb F_q^m$ 为 $g$ 的全各向同性子空间（$g|_W\equiv 0$），记 $V_0:=\ker(g)$。若 $e\in W\setminus V_0$ 是 $f|_W$ 的非奇异零点（即 $f(e)=0$ 且 $\nabla(f|_W)(e)\ne 0$），则 $e$ 自动是 $(f,g)$ 的非奇异零点。

**证明**：对一切 $v\in W$ 有 $g(e+tv)\equiv 0$，对 $t$ 求导得 $\nabla g(e)|_W\equiv 0$；但 $e\notin V_0=\ker(g)$ 故 $\nabla g(e)\ne 0$，而 $\nabla f(e)|_W=\nabla(f|_W)(e)\ne 0$，从而 $\nabla f(e)$ 与 $\nabla g(e)$ 线性无关。$\square$

**引理 3.7**（Step 2 约化引理） 设 $\mathbb F_q$ 为特征 $p\ge 5$ 且基数 $q\ge 7$ 的有限域，三次型 $f$ 与二次型 $g$ 在坐标 $(x_1,x_2,x_3,\dots,x_m)$ 下具有形式
$$
f(x_1,x_2,x_3,\dots,x_m) = f(x_2,x_3,\dots,x_m),\qquad g(x_1,x_2,x_3,\dots,x_m) = x_1 x_2 + g_2(x_3,\dots,x_m),
$$
且 $h(f)\ge 4$（从而 $o(f)\ge 4$）。则 $(f,g)$ 必存在非奇异 $\mathbb F_q$-零点。

**证明**：记 $V':=\mathbb F_q^{m-1}$（坐标为 $(x_2,\mathbf u)$，其中 $\mathbf u=(x_3,\dots,x_m)$），将 $f$ 视作 $V'$ 上的三次型，记其平移核 $K_f:=\ker(f|_{V'})\subset V'$（线性子空间，且 $\dim(V'/K_f)=o(f)\ge 4$），记超平面 $H_2:=\{v\in V':x_2(v)=0\}\subset V'$。按线性型 $x_2$ 能否下降至商空间 $V'/K_f$ 分为两种穷尽情形：
- **情形 (i)：$K_f\not\subset H_2$**（即存在 $u_0\in K_f$ 满足 $x_2(u_0)\ne 0$）。在商空间 $V'/K_f$ 上诱导的非退化三次型 $\bar f$ 满足 $o(\bar f)\ge 4$，由定理 3.4 开头所证光滑零点存在性，$\bar f$ 存在非奇异零点；取其任意提升 $v\in V'$，则 $f(v)=0$ 且 $\nabla_{V'}f(v)\ne 0$。
  - 若 $x_2(v)\ne 0$：令 $v^*:=v$，则 $x_2(v^*)=x_2(v)\ne 0$、$f(v^*)=0$ 且 $\nabla_{V'}f(v^*)\ne 0$；
  - 若 $x_2(v)=0$：令 $v^*:=v+u_0$。因 $u_0\in K_f$，平移不改变 $f$ 的值与梯度，故 $f(v^*)=f(v)=0$、$\nabla_{V'}f(v^*)=\nabla_{V'}f(v)\ne 0$，且 $x_2(v^*)=x_2(v)+x_2(u_0)=x_2(u_0)\ne 0$。
- **情形 (ii)：$K_f\subset H_2$**（即对一切 $u\in K_f$ 有 $x_2(u)=0$）。此时线性型 $x_2:V'\to\mathbb F_q$ 良定义地下降为商空间 $V'/K_f$ 上的非零线性型 $\bar x_2:V'/K_f\to\mathbb F_q$。选取 $V'/K_f$（维数 $r:=o(f)\ge 4$）的一组基使其第一坐标为 $\bar x_2$，对非退化三次型 $\bar f$ 应用定理 3.4（$q\ge 7$），得 $\bar v^*\in V'/K_f$ 满足 $\bar f(\bar v^*)=0$、$\nabla\bar f(\bar v^*)\ne 0$ 且 $\bar x_2(\bar v^*)\ne 0$。取 $\bar v^*$ 的任意代表元 $v^*\in V'$，则 $x_2(v^*)=\bar x_2(\bar v^*)\ne 0$、$f(v^*)=0$ 且 $\nabla_{V'}f(v^*)\ne 0$。

两种情形均得到 $v^*=(x_2^*,\mathbf u^*)\in V'$ 满足 $x_2^*\ne 0,\ f(v^*)=0,\ \nabla_{V'}f(v^*)\ne 0$。令 $x_1^*:=-(x_2^*)^{-1}g_2(\mathbf u^*)$ 并置 $P:=(x_1^*,x_2^*,\mathbf u^*)\in\mathbb F_q^m\setminus\{0\}$，则 $f(P)=g(P)=0$，且 $\nabla f(P)=(0,\ \nabla_{V'}f(v^*))$（非零），$\nabla g(P)=(x_2^*,\ x_1^*,\ \nabla g_2(\mathbf u^*))$（首分量 $x_2^*\ne 0$），故 $\nabla f(P)$ 与 $\nabla g(P)$ 线性无关，$P$ 为 $(f,g)$ 的非奇异零点。$\square$

---

### 3.3 分支一：$\operatorname{rank}(g)=4$

**命题 3.8**（$\operatorname{rank}(g)=4$ 的情形） 在定理 3.1 条件下，若 $\operatorname{rank}(g)=4$，则 $(f,g)$ 必存在非奇异 $\mathbb F_q$-零点。

**证明**：因 $h(g)\ge 3$ 且 $\operatorname{rank}(g)=4$，故 Witt 指数 $w(g)=4-h(g)\le 1$；又有限域上任何 $4$ 元非退化二次型均各向同性，故 $w(g)=1,\ h(g)=3$，即 $g$ 为椭圆型秩 $4$ 二次型。选基使 $g(y,z)=z_1z_2+z_3^2-\varepsilon z_4^2$（$\varepsilon\in\mathbb F_q^\times\setminus(\mathbb F_q^\times)^2$），其中 $y=(y_1,\dots,y_a)$ 为 $V_0:=\ker(g)$ 上的坐标，$a=m-4\ge 3$（由 $m\ge 7$）。记 $Q_2(\mathbb F_q):=\{z\in\mathbb F_q^4\setminus\{0\}:g(z)=0\}$。对每个 $v\in Q_2(\mathbb F_q)$，置 $W_v:=V_0\oplus\mathbb F_q v$，则 $g|_{W_v}\equiv 0$ 且 $\operatorname{codim}(W_v)=3$，由第 2.1 节限制不等式与 $(\star)$ 得 $h(f|_{W_v})\ge h(f,g)-3\ge 3$。

- **情形 1**：存在 $v\in Q_2(\mathbb F_q)$ 使 $o(f|_{W_v})\ge 4$。记 $K_v:=\ker(f|_{W_v})\subset W_v$。
  - 若 $K_v\not\subset V_0$：取 $u_0\in K_v\setminus V_0$，并由 $o(f|_{W_v})\ge 4$（同引理 3.7 情形 (i)）取 $f|_{W_v}$ 的非奇异零点 $u\in W_v$。若 $u\notin V_0$ 置 $e:=u$；若 $u\in V_0$ 置 $e:=u+u_0\notin V_0$。由引理 3.6 得 $e$ 为 $(f,g)$ 的非奇异零点。
  - 若 $K_v\subset V_0$：因 $V_0\subset W_v$ 为超平面，沿 $v$ 方向的坐标 $t$（在 $V_0$ 上为零）良定义地下降为 $W_v/K_v$ 上的非零线性型。对商空间上的非退化三次型 $\bar f$（$o(\bar f)\ge 4$）应用定理 3.4（$q\ge 7$）得 $t\ne 0$ 的非奇异零点，其任意提升 $e\in W_v\setminus V_0$ 即由引理 3.6 为 $(f,g)$ 的非奇异零点。

- **情形 2**：对一切 $v\in Q_2(\mathbb F_q)$ 均有 $o(f|_{W_v})=3$（因 $o(f|_{W_v})\ge h(f|_{W_v})\ge 3$）。此时对每个 $v\in Q_2(\mathbb F_q)$，诱导型 $\bar f_v$ 在三维商空间 $W_v/K_v$ 上满足 $h(\bar f_v)=h(f|_{W_v})\ge 3$，故 $\bar f_v$ 各向异性（否则沿非零零点的一维直线将给出 $h(\bar f_v)\le 2$）。令 $U:=\ker(f|_{V_0})$、$r_0:=o(f|_{V_0})=\dim(V_0/U)$。
  1. **消去 $U$**：对任意 $v\in Q_2(\mathbb F_q)$ 与 $u\in U$，由 $f(u)=f(0+u)=f(0)=0$ 及 $\bar f_v$ 在 $W_v/K_v$ 上各向异性知 $u\in K_v$，即 $U\subset V_0\cap K_v$；反之显然 $V_0\cap K_v\subset\ker(f|_{V_0})=U$，故 $U=V_0\cap K_v$ 对一切 $v\in Q_2(\mathbb F_q)$ 成立。由此 $V_0/U\hookrightarrow W_v/K_v$，得 $r_0\le 3$。进一步，因 $U\subset K_v$，对任意 $\mathbf u\in U$ 与 $v\in Q_2(\mathbb F_q)$，$D_{\mathbf u}f(y,v)=0$ 对一切 $y\in V_0$ 成立。由于 $D_{\mathbf u}f(y,z)$ 是次数 $2$ 的齐次多项式，由引理 3.2（$d=2,\ r=4\ge 3,\ q\ge 5$）存在常数 $c(\mathbf u)\in\mathbb F_q$ 使 $D_{\mathbf u}f(y,z)=c(\mathbf u)g(z)$。将 $U$ 的一组基 $\{\mathbf u_1,\dots,\mathbf u_s\}$ 扩充为 $V_0$ 的基 $\{\mathbf u_1,\dots,\mathbf u_s,\mathbf u_{s+1},\dots,\mathbf u_a\}$，记对应的对偶坐标线性型为 $y_1,\dots,y_a$（在 $z$-直和项上取零），置线性型 $l_0(y,z):=\sum_{j=1}^s c(\mathbf u_j)y_j\in V^*$ 与等价型 $\tilde f:=f-l_0 g$。因 $g(z)$ 不含 $y_j$，对每个 $1\le j\le s$ 有
     $$
     D_{\mathbf u_j}\tilde f = \frac{\partial\tilde f}{\partial y_j} = \frac{\partial f}{\partial y_j} - c(\mathbf u_j)g(z) \equiv 0.
     $$
     因 $p\ge 5>3=\deg\tilde f$，故 $\mathbf u_j\in\ker(\tilde f)\cap\ker(g)$（$1\le j\le s$）。由 $m=o(f,g)$ 的极小性（第 2.1 节）得 $s=0$，即 $U=\{0\}$，从而 $a=r_0\le 3$。
  2. **导出矛盾**：结合 $a=m-4\ge 3$ 与 $a\le 3$ 得 $a=r_0=3$，且 $f|_{V_0}=N_3(y_1,y_2,y_3)$ 为 $3$ 元各向异性三次型。因 $p\ge 5>3$，三个偏导 $\partial_1 N_3,\partial_2 N_3,\partial_3 N_3$ 线性无关（若 $\sum_{i=1}^3 c_i\partial_i N_3\equiv 0$ 且 $c\ne 0$，由 Euler 恒等式得 $3N_3(c)=\sum c_i\partial_i N_3(c)=0$，与 $N_3$ 各向异性矛盾）。对每个 $v\in Q_2(\mathbb F_q)$，由 $V_0\cap K_v=U=\{0\}$ 及 $\dim(W_v)=4,\ \dim(W_v/K_v)=3$ 知 $W_v=V_0\oplus K_v$，故存在唯一 $\alpha(v)=(\alpha_1(v),\alpha_2(v),\alpha_3(v))\in\mathbb F_q^3$ 使 $v-\alpha(v)\in K_v$，从而对一切 $(y,t)$ 有 $f(y,tv)=N_3(y+t\alpha(v))$。比较 $t^1$ 系数得
     $$
     \sum_{j=1}^4 v_j\frac{\partial f}{\partial z_j}(y,0) = \sum_{i=1}^3\alpha_i(v)\frac{\partial N_3}{\partial y_i}(y) \qquad (\forall\,v\in Q_2(\mathbb F_q)).
     $$
     在 $Q_2(\mathbb F_q)$ 中取 $\mathbb F_q^4$ 的一组基 $v^{(1)}=(1,0,0,0),\ v^{(2)}=(0,1,0,0),\ v^{(3)}=(-1,1,1,0),\ v^{(4)}=(\varepsilon,1,0,1)$，设线性型 $L_1(z),L_2(z),L_3(z)$ 由 $L_i(v^{(k)})=\alpha_i(v^{(k)})$ 唯一确定。因上式左端关于 $v$ 线性，对一切 $v\in\mathbb F_q^4$ 均有 $\sum_{j=1}^4 v_j\partial_{z_j}f(y,0)=\sum_{i=1}^3 L_i(v)\partial_i N_3(y)$；与上式对照并由 $\{\partial_i N_3\}$ 线性无关得 $\alpha_i(v)=L_i(v)$（$\forall\,v\in Q_2(\mathbb F_q)$）。于是三次型 $\Delta(y,z):=f(y,z)-N_3(y_1+L_1(z),y_2+L_2(z),y_3+L_3(z))$ 在所有 $V_0\times Q_2(\mathbb F_q)$ 上为零；由引理 3.2（$d=3,\ r=4\ge 3,\ q\ge 7$）得 $g(z)\mid\Delta(y,z)$，即存在线性型 $L$ 使 $f-Lg=N_3(y_1+L_1(z),y_2+L_2(z),y_3+L_3(z))$，从而 $h(f-Lg)\le 3<4$，与 $(\star)$ 矛盾。$\square$

---

### 3.4 分支二：$\operatorname{rank}(g)\ge 5$ 与仿射各向同性平面三次切片

**命题 3.9**（Step 1、Step 2 与一般情形 $f_2\ne\lambda g_2$ 的击穿） 在定理 3.1 条件下设 $b:=\operatorname{rank}(g)\ge 5$。则要么 $(f,g)$ 已存在非奇异 $\mathbb F_q$-零点，要么 $(f,g)$ 经等价变换与至多乘 $f$ 以非零标量后化为如下残余标准型
$$
\tilde f(x_1,x_2,\mathbf u) = x_1^2 x_2 + f_3(x_2,\mathbf u),\qquad g(x_1,x_2,\mathbf u) = x_1 x_2 + g_2(\mathbf u), \tag{$\dagger$}
$$
其中 $\mathbf u=(x_3,\dots,x_m)\in\mathbb F_q^{m-2}$，且保持条件 $(\star)$、$m=o(\tilde f,g)\ge 7$、$r:=\operatorname{rank}(g_2)=b-2\ge 3$、$h(g_2)=h(g)-1\ge 2$ 与 $s:=\dim\ker(g_2)=m-2-r$（满足 $s+r=m-2\ge 5$）。

**证明**：1. **Step 1（构造使 $\nabla g(e_1)\ne 0$ 的零点）**：选基使 $g(y,z)=g(z_1,\dots,z_b)$ 非退化，$a:=m-b\ge 0$。因齐次系统 $(f,g)$ 含原点（零点集非空）且次数和 $\delta=3+2=5<7\le m=a+b$，由 Warning 数量下界定理（Warning [17]；见 Schmidt [13, Theorem 1E, p. 137] 与 Zahid [19, 作者稿 v1 第 11 页引理 5]）得公共仿射零点数 $N(f,g)\ge q^{a+b-5}\ge q^a$（因 $b\ge 5$）。若一切公共零点均满足 $z=0$，由于 $\{z=0\}$ 恰含 $q^a$ 个点，故 $f(y,0)=0$ 对一切 $y\in\mathbb F_q^a$ 成立；因 $q\ge 7>3=\deg f$，由 Schmidt [13, Lemma 3A] 知 $f(y,0)\equiv 0$ 作为多项式恒为零（$a=0$ 时 $N(f,g)=1<q^{m-5}$ 已立即矛盾），故 $f$ 与 $g$ 在余维数为 $b$ 的子空间 $\{z=0\}$ 上均恒为零，得 $b\ge h(f,g)\ge 6$。代回 Warning 下界得 $N(f,g)\ge q^{a+b-5}\ge q^{a+1}>q^a$，矛盾。故存在公共零点 $e_1=(y^{(1)},z^{(1)})$ 使 $z^{(1)}\ne 0$，由 $g(z)$ 非退化且 $\operatorname{char}(\mathbb F_q)\ne 2$ 得 $\nabla g(e_1)\ne 0$。

2. **正规化与 Step 2**：若 $e_1$ 已非奇异则完毕。否则换基令 $e_1=(1,0,\dots,0)$，写 $f=x_1^2 f_1(x')+x_1\hat f_2(x')+\hat f_3(x')$ 与 $g=x_1 g_1(x')+\hat g_2(x')$（$x'=(x_2,\dots,x_m),\ g_1\not\equiv 0$）。由 $\nabla f(e_1),\nabla g(e_1)$ 线性相关得 $f_1=\lambda_0 g_1$，以 $f-\lambda_0 x_1 g$ 代 $f$ 消去 $x_1^2$ 项。再在 $x'$ 中换基令 $g_1(x')=x_2$，写 $\hat g_2(x_2,\mathbf u)=x_2(\mu x_2+L_0(\mathbf u))+g_2(\mathbf u)$ 并作可逆代换 $x_1\mapsto x_1-\mu x_2-L_0(\mathbf u)$ 使 $g=x_1x_2+g_2(\mathbf u)$（这里 $r=\operatorname{rank}(g_2)=b-2\ge 3$ 且由 Witt 指数 $w(g)=w(g_2)+1$ 得 $h(g_2)=h(g)-1\ge 2$）；最后从 $f$ 的 $x_1$ 系数中分解 $x_2 l_2(x_2,\mathbf u)+f_2(\mathbf u)$ 并减去 $l_2(x_2,\mathbf u)g$，即化为等价系统
   $$
   f(x_1,x_2,\mathbf u) = x_1 f_2(\mathbf u) + f_3(x_2,\mathbf u),\qquad g(x_1,x_2,\mathbf u) = x_1 x_2 + g_2(\mathbf u).
   $$
   若 $f_2\equiv 0$，因 $(\star)$ 给出 $h(f)\ge 4$，直接由**引理 3.7** 即得 $(f,g)$ 的非奇异零点。

3. **Step 3 一般情形（$f_2\not\equiv 0$ 且对一切 $\lambda\in\mathbb F_q$ 有 $f_2\ne\lambda g_2$）**：将 $\mathbf u$ 分解为 $\ker(g_2)$ 与秩 $r\ge 3$ 非退化直和项之坐标 $(\mathbf y,\mathbf z)$，使 $g_2(\mathbf u)=g_2(\mathbf z)$。因 $g_2\nmid f_2$，由引理 3.2（$d=2,\ r\ge 3,\ q\ge 5$）存在 $a=(\mathbf y^*,\mathbf z^*)\in\mathbb F_q^{m-2}$ 使 $g_2(\mathbf z^*)=0,\ \mathbf z^*\ne 0$（从而 $a\ne 0$ 且 $\nabla g_2(a)\ne 0$）且 $f_2(a)\ne 0$。令 $x_1^*:=-f_3(0,a)/f_2(a)$ 并置 $P:=(x_1^*,0,a)\in\mathbb F_q^m\setminus\{0\}$，则 $g(P)=f(P)=0$，且 $\nabla f(P)=(f_2(a),*,*)$、$\nabla g(P)=(0,x_1^*,\nabla g_2(a))$，由 $f_2(a)\ne 0$ 与 $\nabla g_2(a)\ne 0$ 知 Jacobian 秩为 $2$，$P$ 为非奇异零点。

4. **归约至 $(\dagger)$**：仅剩 $f_2=\lambda g_2$（$\lambda\in\mathbb F_q^\times$）。令 $\tilde f:=-\lambda^{-1}(f-\lambda x_1 g)=x_1^2 x_2-\lambda^{-1}f_3(x_2,\mathbf u)$，重记 $-\lambda^{-1}f_3$ 为 $f_3$ 即得 $(\dagger)$，且保持 $(\star)$、$m=o(\tilde f,g)$ 及非奇异零点集。$\square$

在标准型 $(\dagger)$ 中，定义四次型 $\tilde H(x_2,\mathbf u):=x_2 f_3(x_2,\mathbf u)+g_2(\mathbf u)^2$、三次型 $C_3(\mathbf u):=f_3(0,\mathbf u)$ 及光滑各向同性点集 $Z_{\mathrm{sm}}:=\{\mathbf a\in\mathbb F_q^{m-2}:g_2(\mathbf a)=0,\ \nabla g_2(\mathbf a)\ne 0\}$。

**引理 3.10**（标准型 $(\dagger)$ 的非奇异提升准则） 若 $(x_2^*,\mathbf u^*)\in\mathbb F_q^{m-1}$ 是 $\tilde H$ 的非奇异零点且 $x_2^*\ne 0$，则 $\big(-(x_2^*)^{-1}g_2(\mathbf u^*),\ x_2^*,\ \mathbf u^*\big)$ 是 $(\tilde f,g)$ 的非奇异零点。

**证明**：置 $x_1^*:=-(x_2^*)^{-1}g_2(\mathbf u^*)$，则 $g=0$ 且 $\tilde f=(x_2^*)^{-1}\tilde H=0$。若 $\nabla\tilde f=(2x_1^*x_2^*,(x_1^*)^2+\partial_{x_2}f_3,\nabla_{\mathbf u}f_3)$ 与 $\nabla g=(x_2^*,x_1^*,\nabla g_2)$ 线性相关，比较首分量得 $\nabla\tilde f=2x_1^*\nabla g$，代入得 $\partial_{x_2}\tilde H=f_3+x_2^*\partial_{x_2}f_3=f_3+x_2^*(x_1^*)^2=\tilde f=0$ 及 $\nabla_{\mathbf u}\tilde H=x_2^*\nabla_{\mathbf u}f_3+2g_2\nabla g_2=(2x_1^*x_2^*+2g_2)\nabla g_2=0$，与 $\nabla\tilde H\ne 0$ 矛盾。$\square$

**定理 3.11**（仿射各向同性平面三次切片定理） 在标准型 $(\dagger)$ 中（仅需 $\operatorname{char}(\mathbb F_q)\ge 5$ 且 $q\ge 5$），设存在 $g_2$ 的二维全各向同性子空间 $U=\mathrm{span}(b_1,b_2)\subset\mathbb F_q^{m-2}$ 及向量 $a_0\in U^\perp$（关于对称双线性型 $M_{g_2}$ 正交），使得：(1) $g_2(a_0)\ne 0$；(2) 对一切 $u\in U\setminus\{0\}$ 有 $C_3(u)\ne 0$。则 $\tilde H$ 必有满足 $x_2=1$ 的非奇异零点，从而 $(\tilde f,g)$ 必存在非奇异 $\mathbb F_q$-零点。

**证明**：对任意 $k\in\mathbb F_q$，在仿射平面 $x_2=1,\ \mathbf u=ka_0+sb_1+tb_2$ 上有 $g_2(ka_0+sb_1+tb_2)=k^2 g_2(a_0)$ 与 $(s,t)$ 无关，故 $\tilde H$ 降次为平面三次多项式
$$
P_k(s,t) := \tilde H(1,ka_0+sb_1+tb_2) = f_3(1,ka_0+sb_1+tb_2) + k^4 g_2(a_0)^2.
$$
其三次齐次首项 $C_3|_U(s,t)$ 在 $\mathbb F_q^2\setminus\{0\}$ 上无零点，因而在 $\mathbb F_q$ 上不可约，在 $\mathbb F_{q^3}$ 上分解为 $c\prod_{j=0}^2(s+\alpha^{q^j}t)$（$c=C_3(b_1)\in\mathbb F_q^\times,\ \alpha\in\mathbb F_{q^3}\setminus\mathbb F_q$）。设 $\alpha$ 在 $\mathbb F_q$ 上的极小多项式为 $T^3+c_2T^2+c_1T+c_0$，则由根与系数关系得 $\alpha^q+\alpha^{q^2}=-c_2-\alpha$ 且 $\alpha^q\alpha^{q^2}=\alpha^2+c_2\alpha+c_1$，故 $\{1,\ \alpha^q+\alpha^{q^2},\ \alpha^q\alpha^{q^2}\}$ 与 $\{1,\alpha,\alpha^2\}$ 经对角元为 $(1,-1,1)$ 的可逆三角阵互换，是 $\mathbb F_{q^3}/\mathbb F_q$ 的一组基。

若对某 $k\in\mathbb F_q$，$P_k$ 在 $\overline{\mathbb F}_q$ 上可约，则 $P_k$ 必有一次不可约因子；规范化使 $s$ 系数为 $1$ 并对照齐次三次首项，该因子形如 $L_0=s+\alpha^{q^{j_0}}t+\beta'$（$j_0\in\{0,1,2\},\ \beta'\in\overline{\mathbb F}_q$）。因 $P_k\in\mathbb F_q[s,t]$，同时将 Frobenius 自同构 $\sigma:x\mapsto x^q$ 作用于斜率与截距，得整条轨道 $\sigma^m(L_0)=s+\alpha^{q^{j_0+m}}t+(\beta')^{q^m}$（$m=0,1,2$）均为 $P_k$ 的一次因子。因 $\alpha,\alpha^q,\alpha^{q^2}$ 两两相异，将此轨道循环重编号，取斜率为 $\alpha$ 的一次因子记作 $L=s+\alpha t+\beta$（$\beta\in\overline{\mathbb F}_q$），于是 $L,\ \sigma(L),\ \sigma^2(L)$ 两两不相伴且均整除三次多项式 $P_k$，从而 $P_k(s,t)=c\,L\cdot\sigma(L)\cdot\sigma^2(L)$。由此斜率为 $\alpha$ 的关于 $s$ 首一的一次因子在 $P_k$ 中唯一；又因 $\alpha\in\mathbb F_{q^3}$，$\sigma^3(L)=s+\alpha t+\sigma^3(\beta)$ 仍整除 $P_k$ 且斜率为 $\alpha$，由唯一性得 $\sigma^3(\beta)=\beta$，即 $\beta\in\mathbb F_{q^3}$。于是 $P_k(s,t)=c\prod_{j=0}^2(s+\alpha^{q^j}t+\beta^{q^j})$，展开得其 $(s^2,st,t^2)$ 系数为
$$
\Big(c\operatorname{Tr}(\beta),\ c\operatorname{Tr}\big(\beta(\alpha^q+\alpha^{q^2})\big),\ c\operatorname{Tr}\big(\beta\alpha^q\alpha^{q^2}\big)\Big),
$$
其中 $\operatorname{Tr}=\operatorname{Tr}_{\mathbb F_{q^3}/\mathbb F_q}$。因 $\mathbb F_{q^3}/\mathbb F_q$ 可分，迹配对非退化，上述映射为 $\mathbb F_q$-线性同构 $\mathbb F_{q^3}\xrightarrow{\sim}\mathbb F_q^3$。而 $P_k(s,t)$ 的 $(s^2,st,t^2)$ 系数关于 $k$ 次数至多为 $1$，故存在与 $k$ 无关的 $\beta_0,\beta_1\in\mathbb F_{q^3}$ 使每个可约 $k$ 对应的 $\beta$ 必满足 $\beta=\beta_0+k\beta_1$。再比较常数项 $(s,t)=(0,0)$ 得
$$
f_3(1,ka_0)+k^4 g_2(a_0)^2 = c\,N_{\mathbb F_{q^3}/\mathbb F_q}(\beta_0+k\beta_1).
$$
左端关于 $k$ 恰好 $4$ 次（首项 $g_2(a_0)^2\ne 0$），右端次数至多 $3$，故至多 $4$ 个 $k\in\mathbb F_q$ 使 $P_k$ 可约。因 $q\ge 5>4$，存在 $k\in\mathbb F_q$ 使 $P_k$ 绝对不可约。

对该 $k$，因 $C_3|_U$ 在 $\mathbb F_q$ 上不可约，射影闭包 $\overline{\{P_k=0\}}\subset\mathbb P^2_{\mathbb F_q}$ 在无穷远线上无 $\mathbb F_q$-点；由引理 3.3(2)（$q\ge 5$），它至少有 $q+1-\lfloor 2\sqrt q\rfloor\ge 2$ 个非奇异 $\mathbb F_q$-射影点，必全部落于仿射图 $(s^*,t^*)\in\mathbb F_q^2$ 中，于是 $(1,ka_0+s^*b_1+t^*b_2)$ 为 $\tilde H$ 的非奇异零点，由引理 3.10 完毕。$\square$

**命题 3.12**（标准型 $(\dagger)$ 全部残余情形的完整闭合） 在定理 3.1 条件下设 $(\tilde f,g)$ 处于标准型 $(\dagger)$（$m\ge 7,\ r=\operatorname{rank}(g_2)\ge 3,\ s+r=m-2\ge 5,\ q\ge 7$）。则 $(\tilde f,g)$ 必存在非奇异 $\mathbb F_q$-零点。

**证明**：记 $V_0:=\ker(g_2)\subset\mathbb F_q^{m-2}$（$\dim V_0=s$），按 $C_3$ 在 $Z_{\mathrm{sm}}$ 与 $V_0$ 上的取值穷尽三类情形：

**情形 I：存在 $b\in Z_{\mathrm{sm}}$ 使 $C_3(b)=0$。** 写 $f_3(x_2,\mathbf u)=cx_2^3+x_2^2 L_1(\mathbf u)+x_2 Q_2(\mathbf u)+C_3(\mathbf u)$，考查公共零点 $P_b=(0,0,b)\ne 0$，其梯度为 $\nabla\tilde f(P_b)=(0,Q_2(b),\nabla C_3(b))$、$\nabla g(P_b)=(0,0,\nabla g_2(b))$。若 $Q_2(b)\ne 0$ 或 $\nabla C_3(b)\nparallel\nabla g_2(b)$，则 $P_b$ 已非奇异。否则 $Q_2(b)=0$ 且 $\nabla C_3(b)=\lambda_0\nabla g_2(b)$，由 $p\ge 5$ 知对一切 $y\in b^\perp$（关于 $M_{g_2}$ 正交）有 $3M_{C_3}(b,b,y)=\nabla C_3(b)\cdot y=0$ 即 $M_{C_3}(b,b,y)=0$。在 $\mathbb F_q^{m-2}$ 中选取包含 $b$ 的双曲平面并作正交分解，写 $\mathbf u=(z_1,z_2,z')$ 使 $b=(1,0,0)$、$g_2=z_1z_2+q_0(z')$（$b^\perp=\{z_2=0\}$）。上述三条件保证 $f_3(x_2,z_1,0,z')$ 中无 $z_1^3$ 与 $z_1^2$ 项，即 $\tilde H(1,z_1,0,z')=\alpha_2(z')z_1+(f_3(1,0,0,z')+q_0(z')^2)$（$\deg\alpha_2\le 2$）。
- 若 $\alpha_2(z')\not\equiv 0$：由 $\deg\alpha_2\le 2<q$ 取 $z'^*$ 使 $\alpha_2(z'^*)\ne 0$ 并线性解出 $z_1^*$，得 $\partial_{z_1}\tilde H=\alpha_2(z'^*)\ne 0$，由引理 3.10 完毕。
- 若 $\alpha_2(z')\equiv 0$：因齐次三次型 $f_3(x_2,z_1,0,z')$ 中 $z_1$ 的一次项系数是关于 $(x_2,z')$ 的齐次二次型，且在 $x_2=1$ 处恒为零，故该系数恒为零，于是 $f_3(x_2,z_1,z_2,z')$ 中一切含 $z_1$ 项均被 $z_2$ 整除，写 $f_3=\gamma z_1^2 z_2+z_1 z_2 L'(x_2,z_2,z')+\hat f_3(x_2,z_2,z')$。作等价变换 $\tilde f_1:=\tilde f-L'(x_2,z_2,z')g$，置 $\check f_3:=\hat f_3-L' q_0$，得
  $$
  \tilde f_1 = x_1^2 x_2 - x_1 x_2 L'(x_2,z_2,z') + \gamma z_1^2 z_2 + \check f_3(x_2,z_2,z'),\qquad g = x_1 x_2 + z_1 z_2 + q_0(z').
  $$
  - 若 $\gamma=0$：$\tilde f_1$ 不含 $z_1$，将 $g$ 写为 $z_1 z_2+(x_1 x_2+q_0(z'))$，由 $(\star)$ 知 $h(\tilde f_1)\ge 4$，以 $(z_1,z_2)$ 扮演引理 3.7 中的 $(x_1,x_2)$ 直接调用**引理 3.7** 即得非奇异零点。
  - 若 $\gamma\ne 0$：代入 $x_2=1,\ z_2=-\gamma,\ x_1=-\gamma t,\ z_1=-t$ 及 $q_0(z')=0$，得 $g\equiv 0$ 且 $\tilde f_1=\gamma L'(1,-\gamma,z')t+\check f_3(1,-\gamma,z')$。若存在 $z'^*$ 使 $q_0(z'^*)=0$ 且 $L'(1,-\gamma,z'^*)\ne 0$，线性解出 $t^*$ 得 $P=(-\gamma t^*,1,-t^*,-\gamma,z'^*)$，沿方向 $v_{\mathrm{dir}}=(-\gamma,0,-1,0,0)$ 有 $\nabla g(P)\cdot v_{\mathrm{dir}}=0,\ \nabla\tilde f_1(P)\cdot v_{\mathrm{dir}}=\gamma L'(1,-\gamma,z'^*)\ne 0$ 且 $\partial_{x_1}g(P)=1\ne 0$，故 $P$ 非奇异。否则 $L'(1,-\gamma,z')=0$ 对一切 $q_0(z')=0$ 成立，取 $z'=0$ 得 $L'(x_2,z_2,z')=\delta(z_2+\gamma x_2)+L''(z')$，其中 $L''(z')=0$ 当 $q_0(z')=0$。断言必存在 $v\in\mathbb F_q^{m-4}$ 使 $q_0(v)=0$ 且 $\check f_3(0,0,v)\ne 0$：若不然，当 $\operatorname{rank}(q_0)\ge 3$ 时由引理 3.2（$d=3,\ q\ge 7$）得 $q_0(z')\mid\check f_3(0,0,z')$，写 $\check f_3(0,0,z')=M(z')q_0(z')$ 则 $\tilde f_1-M(z')g\in (x_2,z_2)$，得 $h(\tilde f_1-Mg)\le 2<4$ 矛盾；当 $k:=\operatorname{rank}(q_0)\le 2$ 时，令 $x_2=z_2=0$ 及 $q_0$ 的 $k$ 个有效坐标为零，在此余维数 $2+k\le 4$ 的子空间 $W$ 上 $g|_W\equiv 0$ 且 $\check f_3(0,0,z')|_W$ 在所有 $\mathbb F_q$-点为零（$q\ge 7>3$），故 $\tilde f_1|_W\equiv 0$，得 $h(\tilde f_1,g)\le 4<6$ 矛盾。取定该 $v$（自动 $v\ne 0$）及任一 $\alpha\in\mathbb F_q^\times\setminus\{-\gamma\}$，置 $P(t,s):=(\alpha t,1,-t,\alpha,sv)$，则 $g(P(t,s))\equiv 0$ 且 $L''(sv)=0$，展开得
    $$
    \alpha(\alpha+\gamma)\,\tilde f_1(P(t,s)) = \Big(\alpha(\alpha+\gamma)\Big(t-\frac{\delta}{2}\Big)\Big)^2 - P_3(s),
    $$
    其中 $P_3(s):=\alpha(\alpha+\gamma)\big(\frac{\delta^2}{4}\alpha(\alpha+\gamma)-\check f_3(1,\alpha,sv)\big)$ 恰为三次多项式（$s^3$ 首项 $-\alpha(\alpha+\gamma)\check f_3(0,0,v)\ne 0$）。由引理 3.3(3) 取 $Y^2=P_3(s)$ 的非奇异仿射点 $(Y^*,s^*)$ 并令 $t^*:=\frac{\delta}{2}+\frac{Y^*}{\alpha(\alpha+\gamma)}$，则 $\nabla g(P)\cdot\partial_t P=\nabla g(P)\cdot\partial_s P=0$、$\partial_{x_1}g(P)=1\ne 0$，而 $\nabla\tilde f_1(P)\cdot\partial_t P=2Y^*$ 与 $-\alpha(\alpha+\gamma)\,\nabla\tilde f_1(P)\cdot\partial_s P=P_3'(s^*)$ 不全为零，故 $P(t^*,s^*)$ 为 $(\tilde f_1,g)$ 的非奇异零点。

**情形 II：对一切 $b\in Z_{\mathrm{sm}}$ 均有 $C_3(b)\ne 0$，且要么 $r\ge 5$，要么 $r\in\{3,4\}$ 但存在 $b_2\in V_0$ 使 $C_3(b_2)\ne 0$。**
- 若 $r\ge 5$：在 $g_2$ 的秩 $r$ 非退化直和项上，正交分解为两个双曲平面与秩 $r-4\ge 1$ 的余项；各从两个双曲平面取一非零各向同性向量 $b_1,b_2$ 构成二维全各向同性子空间 $U=\mathrm{span}(b_1,b_2)$（$U\setminus\{0\}\subset Z_{\mathrm{sm}}$），并在余项中取 $a_0\in U^\perp$ 使 $g_2(a_0)\ne 0$。
- 若 $r\in\{3,4\}$ 且存在 $b_2\in V_0$ 使 $C_3(b_2)\ne 0$：在 $g_2$ 的秩 $r$ 非退化直和项上分解出一个双曲平面与秩 $r-2\ge 1$ 的余项，取双曲平面中非零各向同性向量 $b_1$ 及余项中满足 $g_2(a_0)\ne 0$ 的向量 $a_0$，置 $U:=\mathrm{span}(b_1,b_2)$。对一切 $u=sb_1+tb_2\in U\setminus\{0\}$，若 $s\ne 0$ 则 $u\in Z_{\mathrm{sm}}$ 故 $C_3(u)\ne 0$，若 $s=0$ 则 $C_3(tb_2)=t^3 C_3(b_2)\ne 0$，且 $a_0\in U^\perp$。

两种情形均满足**定理 3.11** 全部条件，即得 $(\tilde f,g)$ 的非奇异零点。

**情形 III：对一切 $b\in Z_{\mathrm{sm}}$ 均有 $C_3(b)\ne 0$，$r\in\{3,4\}$，且对一切 $b_2\in V_0=\ker(g_2)$ 均有 $C_3(b_2)=0$。** 因 $C_3|_{V_0}$ 为 $\mathbb F_q$ 上的齐次三次型且 $q\ge 7>3$，由 Schmidt [13, Lemma 3A] 知 $C_3|_{V_0}\equiv 0$ 作为多项式恒为零。考虑线性子空间
$$
W := \big\{(x_1,x_2,\mathbf u)\in\mathbb F_q^m : x_2=0,\ \mathbf u\in\ker(g_2)\big\},
$$
其中 $x_1\in\mathbb F_q$ 自由取值。由 $\operatorname{codim}_{\mathbb F_q^{m-2}}(\ker g_2)=r$ 知 $\operatorname{codim}_{\mathbb F_q^m}(W)=1+r\le 5$（因 $r\in\{3,4\}$）。由标准型 $(\dagger)$ 及 $C_3|_{\ker g_2}\equiv 0$，在 $W$ 上恒有 $g(x_1,0,\mathbf u)=g_2(\mathbf u)\equiv 0$ 与 $\tilde f(x_1,0,\mathbf u)=f_3(0,\mathbf u)=C_3(\mathbf u)\equiv 0$。从而 $h(\tilde f,g)\le\operatorname{codim}_{\mathbb F_q^m}(W)=1+r\le 5$，与 $(\star)$ 要求 $h(\tilde f,g)\ge 6$ 直接矛盾，故情形 III 不可能发生。$\square$

---

### 3.5 定理 3.1 的完成证明

**定理 3.1 的证明**：如第 3 节开头所证，由 $(\star)$ 与 $m=o(f,g)$ 自动推出 $m\ge 7$ 且 $\operatorname{rank}(g)\ge 4$。当 $\operatorname{rank}(g)=4$ 时由命题 3.8 完毕；当 $\operatorname{rank}(g)\ge 5$ 时，由命题 3.9 要么已得非奇异零点，要么化归为标准型 $(\dagger)$，再由命题 3.12 完毕。$\square$

---

## 4 主定理的证明与小素数边界讨论

### 4.1 定理 1.1 与推论 1.2 的证明

**定理 1.1 与推论 1.2 的证明**：设 $K$ 为剩余域 $\mathbb F_q$ 满足 $\operatorname{char}(\mathbb F_q)\ge 5$ 且 $q\ge 7$ 的 $p$ 进域，$n\ge 14$，$Q,C\in K[X_1,\dots,X_n]$ 分别为二次与三次齐次多项式。

1. **降维与零型处理**：若 $n>14$，令 $X_{15}=\cdots=X_n=0$ 得 $14$ 元齐次多项式对 $(Q_0,C_0)$（限制后若单型或两型变零仍属允许情形）；$(Q_0,C_0)$ 在 $K^{14}$ 中的非平凡公共零点补零至 $K^n$ 即得 $(Q,C)$ 的非平凡公共零点。故不妨设 $n=14$。若 $Q\equiv 0$，因 $14\ge 10$，由 $10$ 元三次型的局部零点定理（Lewis [11]、Springer [15]；剩余特征不为 $3$ 时亦见 Dem'yanov [5]），$C$ 在 $K^{14}$ 中必有非平凡零点；若 $C\equiv 0$，因 $14\ge 5$，由 $5$ 元二次型的局部零点定理（Hasse [8]），$Q$ 在 $K^{14}$ 中必有非平凡零点。下设 $Q\not\equiv 0,\ C\not\equiv 0$。

2. **整化与约化链二分**：分别乘以合适的非零 $\pi$ 次幂（不改变公共零点集），置 $F:=\pi^{e_1}C,\ G:=\pi^{e_2}Q\in\mathcal O_K[X_1,\dots,X_{14}]$。若 $(F,G)$ 是 $\Omega$-无底的，由定理 2.4 直接得 $(F,G)$ 从而 $(Q,C)$ 在 $K^{14}$ 中的非平凡公共零点。否则，不存在以 $(F,G)$ 为起点的无穷正增益约化链，故沿有限步正增益约化可抵达某个 $\Omega$-约化系统 $(F^*,G^*)\in\mathcal O_K[X_1,\dots,X_{14}]^2$。由引理 2.3(1) 对有限条约化步归纳，$(F,G)$ 在 $K^{14}$ 中有非平凡公共零点当且仅当 $(F^*,G^*)$ 有非平凡公共零点。

3. **模 $\pi$ 约化、降至有效变元与 Hensel 提升**：记 $(f,g)\in\mathbb F_q[X_1,\dots,X_{14}]^2$ 为 $(F^*,G^*)$ 的模 $\pi$ 约化。由命题 2.5(1)，$(f,g)$ 满足条件 $(\star)$。设 $m:=o(f,g)$，按第 2.1 节定义存在 $\bar\tau\in\mathrm{GL}_{14}(\mathbb F_q)$ 与线性型 $l\in(\mathbb F_q^{14})^*$ 使等价系统 $(f',g')=((f-lg)_{\bar\tau},\ g_{\bar\tau})$ 仅显式含前 $m$ 个变元 $x_1,\dots,x_m$，且将 $(f',g')$ 视为 $\mathbb F_q^m$ 上的系统时仍满足 $o(f',g')=m$ 及 $(\star)$。由定理 3.1，$(f',g')$ 在 $\mathbb F_q^m$ 中存在非奇异零点 $x'\in\mathbb F_q^m\setminus\{0\}$。将其补零记作 $\hat x':=(x',0,\dots,0)\in\mathbb F_q^{14}\setminus\{0\}$，再令 $x^{(0)}:=\bar\tau\hat x'\in\mathbb F_q^{14}\setminus\{0\}$。直接核验得 $g(x^{(0)})=g'(\hat x')=0$，$f(x^{(0)})=f'(\hat x')+l(x^{(0)})g(x^{(0)})=0$，且因 $g(x^{(0)})=0$，梯度满足
   $$
   \binom{\nabla f(x^{(0)})}{\nabla g(x^{(0)})} = \begin{pmatrix} 1 & l(x^{(0)}) \\ 0 & 1 \end{pmatrix}\binom{\nabla f'(\hat x')}{\nabla g'(\hat x')}\bar\tau^{-1},
   $$
   其秩为 $2$，即 $x^{(0)}$ 为 $(f,g)$ 的非奇异 $\mathbb F_q$-零点。由命题 2.5(2)（系统 Hensel 引理），$x^{(0)}$ 提升为 $(F^*,G^*)$ 在 $K^{14}$ 中的非平凡公共零点，进而沿有限条约化步回推得 $(Q,C)$ 在 $K^{14}$ 中的非平凡公共零点。取 $K=\mathbb Q_p$（$q=p$）即得推论 1.2。$\square$

---

### 4.2 关于 $p\in\{2,3,5\}$ 的精确技术边界

第 2 节的 $(\omega_1,\omega_2)$-极小化定理（定理 2.4 与命题 2.5）对**一切** $p$ 进域均成立。第 3 节的有限域几何方法在剩余特征 $p\in\{2,3,5\}$ 处存在以下技术限制（均仅说明本文证明方法受限，并不意味原命题在这些素数处为假）：

- **剩余特征 $p=2$**：特征 $2$ 下二次型不能按 $\frac{1}{2}$ 极化或配方，故第 3 节的有限域几何论证不直接适用。
- **剩余特征 $p=3$**：如第 2.1 节所述，按多项式平移不变定义的平移核 $\ker(\phi)$ 在任意特征下仍为线性子空间；但特征 $3$ 下三次型的平移核与方向导数核 $\{u:D_u\phi\equiv 0\}$ 未必重合（例如 $\phi(x)=x^3$ 满足 $\partial_x\phi\equiv 0$，但 $\ker(\phi)=\{0\}$），这使得命题 3.8 情形 2（由 $\partial_{y_j}\tilde f\equiv 0$ 推出 $y_j$ 消去以及由各向异性推出 $\partial_i N_3$ 线性无关）与命题 3.12 情形 I（$3M_{C_3}$ 极化）无法直接适用。
- **剩余特征 $p=5$**：域 $K$ 本身特征为零；当剩余域基数 $q=5^f$（$f\ge 2$）时，定理 1.1 已覆盖全部此类扩域，而 $q=5$（无论分歧指数为何）均落在定理 1.1 范围之外。具体地，本文证明仍需 $q\ge 7$ 的实际环节包括：（i）引理 3.2 的三次整除论证使用 $2d=6<q$，在命题 3.8 情形 2（秩 $4$）与命题 3.12 情形 I 中调用（后者在 $\operatorname{rank}(q_0)=3$ 时亦可用余维数 $2+3=5<6$ 排除，但引理 3.2 本身不能直接统一放宽至 $q=5$）；（ii）定理 3.4 经引理 3.7 与命题 3.8 情形 1 实际调用的引理 3.3(4)（首项为平方的四次超椭圆曲线仿射点数下界 $q-1-\lfloor 2\sqrt q\rfloor$）在 $q=5$ 处降为 $0$，且确有光滑例 $Y^2=t^4+2$ 在 $\mathbb F_5^2$ 上无仿射点（因 $t^4+2\in\{2,3\}$ 在 $\mathbb F_5$ 中均非平方）。另对独立陈述的定理 3.4，子情形 (b1) 的 $q-5$ 计数与子情形 (b2) 情况 3 的 $\deg\Delta_v<q-1$ 在 $q=5$ 处尚需补充论证；但在本文实际代入（$h\ge 3$）时，含线性因子的 (b1)（$h\le 1$）与在 $\{x_1=U=0\}$ 上恒零的 (b2) 第 2 步（$h\le 2$）均不可达。此外，定理 3.4 中 $\delta=1$ 的齐次五次乘积 $F_2F_3$ 在 $\mathbb F_5^s$ 上仍具求值单射（齐次次数 $d=q$ 在 $\mathbb F_q^s$ 上全零即恒零），且定理 3.11 至多 $4$ 个坏参数在 $q=5$ 处仍足够。

---

## 参考文献

[1] E. Artin, *The Collected Papers of Emil Artin*, S. Lang and J. T. Tate (eds.), Addison-Wesley, 1965.

[2] J. Ax and S. Kochen, *Diophantine problems over local fields. I*, Amer. J. Math. **87** (1965), 605–630.

[3] B. J. Birch, D. J. Lewis, and T. G. Murphy, *Simultaneous quadratic forms*, Amer. J. Math. **84** (1962), 110–115.

[4] A. Cafure and G. Matera, *Improved explicit estimates on the number of solutions of equations over a finite field*, Finite Fields Appl. **12** (2006), no. 2, 155–185.

[5] V. B. Dem'yanov, *On cubic forms in discretely normed fields*, Dokl. Akad. Nauk SSSR (N.S.) **74** (1950), 889–891.

[6] V. B. Dem'yanov, *Pairs of quadratic forms over a complete field with discrete norm with a finite field of residue classes*, Izv. Akad. Nauk SSSR Ser. Mat. **20** (1956), 307–324.

[7] J. H. Dumke, *Diophantine Equations in Many Variables*, Doctoral Dissertation, Georg-August-Universität Göttingen, 2014. Public repository: `https://ediss.uni-goettingen.de/bitstream/11858/00-1735-0000-0023-992F-5/1/Diophantine%20Equations%20in%20Many%20Variables.pdf`.

[8] H. Hasse, *Darstellbarkeit von Zahlen durch quadratische Formen in einem beliebigen algebraischen Zahlkörper*, J. Reine Angew. Math. **153** (1924), 113–130.

[9] H. Hasse, *Zur Theorie der abstrakten elliptischen Funktionenkörper. III*, J. Reine Angew. Math. **175** (1936), 193–208.

[10] S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. **78** (1956), 555–563.

[11] D. J. Lewis, *Cubic homogeneous polynomials over $p$-adic number fields*, Ann. of Math. (2) **56** (1952), 473–478.

[12] D. J. Lewis and S. E. Schuur, *Varieties of small degree over finite fields*, J. Reine Angew. Math. **262/263** (1973), 293–306. DOI: `https://doi.org/10.1515/crll.1973.262-263.293`.

[13] W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in Mathematics, Vol. 536, Springer-Verlag, Berlin, 1976.

[14] W. M. Schmidt, *Simultaneous $p$-adic zeros of quadratic forms*, Monatsh. Math. **90** (1980), no. 1, 45–65.

[15] T. A. Springer, *Some properties of cubic forms over fields with a discrete valuation*, Nederl. Akad. Wetensch. Proc. Ser. A **58** = Indag. Math. **17** (1955), 512–516.

[16] G. Terjanian, *Un contre-exemple à une conjecture d'Artin*, C. R. Acad. Sci. Paris Sér. A–B **262** (1966), A612.

[17] E. Warning, *Bemerkung zur vorstehenden Arbeit von Herrn Chevalley*, Abh. Math. Sem. Univ. Hamburg **11** (1935), 76–83.

[18] A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann, Paris, 1948.

[19] J. Zahid, *Simultaneous zeros of a cubic and quadratic form*, arXiv:1001.1055v1 [math.NT], 2010; published in J. London Math. Soc. (2) **84** (2011), no. 3, 612–630, DOI: `https://doi.org/10.1112/jlms/jdr018`.

[20] J. Zahid, *Zeros of $p$-adic forms*, J. Number Theory **129** (2009), 2439–2456, DOI: `https://doi.org/10.1016/j.jnt.2009.04.004`.

[21] Y. Pourchet, *Formes cubiques sur les corps locaux*, Séminaire Delange-Pisot-Poitou. Théorie des nombres **7** (1965–1966), no. 2, exposé no. 18, pp. 1–9. [Numdam](https://www.numdam.org/item/SDPP_1965-1966__7_2_A6_0/).
