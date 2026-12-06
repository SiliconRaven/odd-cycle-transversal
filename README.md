# 一般图的奇环删除能否按删点数次指数求解？

**可以。** 仓库有两条无需任何算法假设的 Lean 定理。它们分别给出一台固定的确定性多带图灵机，求解一般无向简单图的删点二分化和删边二分化。时间直接计数首次停机前的机器转移。

- [英文预印本](paper.pdf) · [LaTeX 源稿](paper.tex)
- [无条件主定理](OCT/Unconditional.lean)
- [数学证明](PROOF.md)和[逐节核验索引](FORMALIZATION.md)
- [独立研究笔记 · IOCT 的双向等价与条件下界](IOCT.md)
- [可执行的图算法、样例和运行结果](#实际跑图)

## 结论

设 $n$ 为顶点数，$k$ 为二进制输入的删除预算。两项无条件定理的最坏时间界为

$$
(n+2)^{O(1)}\,2^{O(k(\log\log k)^{3/2}/(\log k)^{1/4})}
=(n+2)^{O(1)}\,2^{o(k)}.
$$

指数公式适用于充分大的 $k$。Lean 定理同时覆盖小预算、空图和 $k\ge n$。停机位给出正确的有解或无解判断。有解时，删点版输出删点集和着色，删边版输出原图的删边集。

这回答了 [*After ETH* 第 13 节第 1 问](https://arxiv.org/html/2612.03668v1#S13)中的删点和删边两项。第三项 Independent OCT 要求被删顶点互不相邻。它能否按预算次指数求解仍然开放。[配套笔记](IOCT.md)给出了与二分图双端点独立割的等价性，以及在收敛阈值可计算时对团问题的推论。

**无条件**指主定理没有算法前提。它使用 Lean 的三个标准公理，以及有证明的数学库定理。割覆盖算法在项目内构造，SAT 算法来自锁定版本的 [CSLib Frontier 计数定理](https://github.com/cslib-community/cslib-frontier/blob/225558fa01522cc77217ded9ca1f576067756409/CslibFrontier/Computability/Complexity/FineGrained/CountingNativeModelCount.lean)。导出和内核重放包含这些依赖。

[较早的归约](OCT/Result.lean)还有一个更紧的定量结论。如果 SAT 能达到指数 $O(N\log\log N/\sqrt{\log N})$，OCT 的指数可降到 $O(k\log\log k/(\log k)^{1/4})$。本次接入的 SAT 定理中 $\log\log N$ 有平方，所以**在本仓库的 Lean 证明中，更紧的界仍有条件**。

## 为什么能绕开逐个枚举配色

逐个加入顶点。每当手里有一份删 $m=k+1$ 个点的可行方案 $W$，就尝试少删一个。记 $H=G-W$，它已经可以二染色。

1. **把问题变成割。** 假想恢复 $W$ 中 $r$ 个点，并给它们配好颜色。它们对 $H$ 的邻居提出两类要求，保持原色或翻转颜色。要用至多 $r-1$ 个删点把这两类要求隔开。把每种要求设为一个也允许删除的端点。删端点时可以直接删掉对应的恢复点，代价不会增加。
2. **锁定一份有用的解。** 假如能成功，考虑恢复点数最少的成功方案。它的最小割大小恰好为 $r-1$，且每个最小割都完全落在内部。利用[确定性割覆盖定理](https://arxiv.org/html/2609.29141v1)把网络缩到 $O(m^3)$ 个点，保留所有配色的最小割值。在缩小后的网络上选使源侧可达范围最小的最小割 $X$。算法无须知道该方案或 $X$。
3. **保住同一个割的小子集。** 从两端各建一张路径矩阵。源侧多加的顶点副本能排除割另一侧的点。另一张矩阵带一个形式变量 $z$，可以用在零点的消失阶区分割上的点和源侧的点。于是通过特定的消元顺序，能列出一个短名单，包含 $X$ 的每一个大小为 $j$ 的子集。核心论证见第 3–6 节。
4. **用小子集覆盖整个割。** 列到第 $b$ 层就停。对一个短的已知子集，统计各点在包含它的名单成员中出现的频率。取频率足够高的点组成候选区域。只要某个目标点还没被覆盖，就用它进一步筛选名单。每次筛选都把名单缩小一个大因子，所以在 $b$ 步内必能覆盖全部 $X$。算法通过遍历名单成员的子集实现这一过程，无须猜中目标点。
5. **交给小规模 SAT。** 每次只允许删 $W$ 和一个候选区域内的点。区域外的二分图连通块只需检查邻接要求两两相容，无须给每个点建变量。SAT 在原图上验解。

候选区域有 $2^{O(b\log(2m/b))}$ 个，每次 SAT 只需要 $O(m^2/b)$ 个变量。取 $b$ 约为 $m\sqrt{\log\log m}/(\log m)^{1/4}$，得到上述无条件界。第 11 节解释如何实现确定性割覆盖以及如何接入 SAT 计数机。

## 实际跑图

从仓库根目录执行。图文件第一行是 `n k`，后面每行是无向边的两个端点，编号从 0 开始。结果逐行输出 JSON。顶点版的 `colors` 按原顶点编号排列，`null` 表示删除，0 和 1 表示两种颜色。

~~~powershell
$env:Path = (Resolve-Path '.\.tools\lean-4.37.0-rc1-windows\bin').Path + ';' + $env:Path
lake build
lake env lean --run MatrixRun.lean --general 1 full-runs/examples/bowtie.txt full-runs/examples/k4.txt
lake env lean --run RunEdges.lean edge-runs/examples/bowtie-k2.txt
~~~

一般图模式用迭代压缩生成边界和配色。命令中的 1 是子集层数 $b$。矩阵路径只在小规模时启用。$b=1$ 时限制边界至多 3 个点、内部至多 4 个点。$b=2$ 时分别限 2 个和 3 个。若超限、标号检查失败或较小区域均无解，就对整个内部图调用精确 SAT 搜索。过程记录写入标准错误。

[判定一致性定理](RunAgreement.lean)证明，一般图模式和具有次指数上界的理论机器在所有输入图上给出同样的有解或无解判断。**实际跑图使用可能耗时指数级的精确 SAT 搜索。实测不能证明或代表理论机器的速度。** 仓库没有导出理论机器的巨大完整转移表。

| 运行方式 | 次数 | 结果 |
|---|---:|---|
| [一般图矩阵模式](full-runs/results.jsonl) | 4 | 两种编号的蝴蝶结图均找到唯一删点。K₄ 的预算 1 无解。[12 次压缩、20 次区域查询](full-runs/trace.jsonl)中有 7 次使用非空矩阵，1 次超限。 |
| [单次矩阵压缩](matrix-runs/results.jsonl) | 4 | 含 $b=2$ 的实例和消去非零列的实例。保留完整内部图，逐项检查小整数标号，记录转移多项式和名单。 |
| [全区域删点基准](runs/results.jsonl) | 9 | Petersen 图预算 2 无解，预算 3 有解。两次解释器求解分别约 294 秒和 0.99 秒。 |
| [删边模式](edge-runs/results.jsonl) | 6 | 蝴蝶结图和 K₄ 各需删 2 条边，五边形需删 1 条。 |

23 次计数包含同一图的不同预算和不同实现。Python 检查器单独读取输入与结果。正例检查删除预算和每条保留边的着色，负例穷举预算内的删除可能性。这种检查只适合小图。

~~~powershell
python -B runs/check.py
python -B runs/check.py full-runs/results.jsonl
python -B runs/check.py matrix-runs/results.jsonl
python -B edge-runs/check.py
~~~

## 重放证明

本机已经配好便携 Lean。其他安装了 elan 的机器可省略上面的 PATH 设置，先执行 `lake exe cache get`，再执行 `lake build`。首次还需构建 CSLib 的 SAT 依赖。[工具链](lean-toolchain)和 [Lake 清单](lake-manifest.json)锁定全部版本。

[核验入口](OCT.lean)要求主定理及两项算法存在性定理直接以存在量词开头，传递公理只允许 `propext`、`Classical.choice`、`Quot.sound`。可以在 PowerShell 7 中导出主定理、输入单射、证书解码和依赖，从空环境重放。

~~~powershell
New-Item -ItemType Directory -Force .tools | Out-Null
lake env leanexport OCT.Unconditional -- OCT.vertex_subexponential OCT.edge_subexponential OCT.Tape.input_injective OCT.Tape.ValidOutput.positive OCT.Tape.EdgeValidOutput.positive > .tools/unconditional.ndjson
leanchecker --from-export .tools/unconditional.ndjson
~~~

本机重放返回 `Lean default kernel accepts the solution`。导出文件约 632 MB，留在本机，未纳入 Git。此检查使用 Lean 自身的内核。

## 署名、AI 参与和许可

我以 GitHub 用户名 [SiliconRaven](https://github.com/SiliconRaven) 为笔名。我选定问题并指导研究。OpenAI Codex 等 AI 工具参与了数学推导、Lean 形式化和稿件写作。Codex 执行了构建和证明重放。我尚未独立核对所有数学细节。预印本尚未经同行评审，学术优先权也未确认。

本项目的原创代码、证明和稿件适用 [Apache License 2.0](LICENSE)。外部依赖和引用的材料保留各自的许可。引用预印本时请使用署名 SiliconRaven 和标题 *Odd Cycle Transversal in Subexponential Parameterized Time*。
