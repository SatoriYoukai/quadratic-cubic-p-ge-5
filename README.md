# Nontrivial common zeros of a quadratic form and a cubic form in at least 14 variables over $\mathbb{Q}_p$ for every prime $p\ge 5$

**Theorem.** Let $p\ge 5$ be prime and $n\ge 14$. For any quadratic form $Q$ and cubic form $C$ in the same $n$ variables over $\mathbb{Q}_p$, there is a vector $x\in\mathbb{Q}_p^n$ with $x\ne 0$ and $Q(x)=C(x)=0$. Either or both forms may vanish identically. No diagonal form, rank bound or smoothness assumption is required.

## $\mathbb{Q}_p$ 上一个二次型与一个三次型的非平凡公共零点（$p\ge 5$，至少 14 元）

对每个素数 $p\ge 5$ 和每个整数 $n\ge 14$，在 $\mathbb{Q}_p$ 上任取同一组 $n$ 个变元的二次齐次型 $Q$ 和三次齐次型 $C$，都存在非零向量 $x$ 使 $Q(x)=C(x)=0$。允许一个或两个型恒为零，也允许交叉项、退化和奇异情形。

| Field · 适用域 | Theorem 1.1 in each manuscript · 两篇均见定理 1.1 | Typeset papers · 排印稿 |
|---|---|---|
| Finite extensions $K/\mathbb{Q}_p$ with residue characteristic $p\ge 5$ and residue field size $q\ge 7$ | [局部域上二次型与三次型的非平凡公共零点](proof/p-ge-7.md) | [PDF](paper/p-ge-7.pdf) · [TeX](paper/p-ge-7.tex) |
| $\mathbb{Q}_5$ | [五进域上二次型与三次型混合系统的非平凡公共零点](proof/p-5.md) | [PDF](paper/p-5.pdf) · [TeX](paper/p-5.tex) |

The first paper covers all base fields with $p\ge 7$ and also extensions of $\mathbb{Q}_5$ of residue degree at least two. The second treats $\mathbb{Q}_5$ itself. The papers leave $\mathbb{Q}_3$ and proper finite extensions of $\mathbb{Q}_5$ with residue field $\mathbb{F}_5$ unresolved. A [separate 14-variable counterexample over $\mathbb{Q}_2$](https://github.com/SatoriYoukai/artin-quadratic-cubic-counterexample/tree/552cf6150dd6f588d739da728968d7d49f1a8159) shows why the statement cannot hold at every prime.

第一篇覆盖余特征 $p\ge 5$ 且余域大小 $q\ge 7$ 的有限扩张 $K/\mathbb{Q}_p$，包括所有 $p\ge 7$ 的基域和余域次数至少为二的 $\mathbb{Q}_5$ 有限扩张。第二篇专论 $\mathbb{Q}_5$。两稿均未解决 $\mathbb{Q}_3$ 和余域仍为 $\mathbb{F}_5$ 的 $\mathbb{Q}_5$ 真有限扩张。另项工作在 $\mathbb{Q}_2$ 上给出十四元反例，否定了覆盖所有素数的全称命题。

## Context · 已知结果

Earlier sufficient conditions include $q>293$ in [Zahid, Theorem 1](https://arxiv.org/pdf/1001.1055v1#page=1), and $q>37$ **and** $p\ge 13$ in [Dumke, Theorem 2](https://ediss.uni-goettingen.de/bitstream/11858/00-1735-0000-0023-992F-5/1/Diophantine%20Equations%20in%20Many%20Variables.pdf#page=10). For $K=\mathbb{Q}_p$, one has $q=p$.

Zahid 的充分条件为 $q>293$，Dumke 的充分条件为 $q>37$ 且 $p\ge 13$。在基域上，后一条件等价于 $p\ge 41$。

## Credits and citation · 署名与引用

SatoriYoukai maintains these Chinese research manuscripts. Two Gemini 4 Neon agents in AGY independently developed the proofs, one for each paper. GPT-6.3 Astra assisted with internal review. The proofs are written arguments without Lean formalizations. No claim of priority or journal peer review is made.

两份中文研究稿由 SatoriYoukai 整理发布。两位 AGY Gemini 4 Neon 研究助手各自独立完成一篇纸面证明，GPT-6.3 Astra 协助内部复核。两稿均未作 Lean 形式化，不主张首创或已通过期刊同行评议。

For citation, use [CITATION.cff](CITATION.cff) and include the manuscript title, theorem number and full commit hash. 引用时请注明所用稿件的题名、定理编号及完整提交哈希。参见 [version checks · 版本校验](VERIFICATION.md)。
