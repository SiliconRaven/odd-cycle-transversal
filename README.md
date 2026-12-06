# 一般图的奇环删除能否按删点数次指数求解？

在[确定性割覆盖定理](https://arxiv.org/html/2609.29141v1)和确定性次指数 3-SAT 的前提下，答案是肯定的。**Lean 已证明存在一台固定的确定性多带图灵机，在下表所列的时间内求解一般图上的奇环删除。时间直接计数首次停机前的机器转移。**

- [机器步数主定理和删边推论](OCT/Result.lean)
- [完整数学证明](PROOF.md)
- [逐节核验索引、算法差异与成本模型](FORMALIZATION.md)

## 结论

输入是一张任意有限无向简单图和删点预算 $k$。算法找出至多 $k$ 个点，使余图可以二染色，或正确判定无解。设 $N$ 为 SAT 变量数，$n$ 为图的顶点数，$k$ 用二进制表示。下表省略了 SAT 输入长度的多项式因子。

| 3-SAT 判定算法的时间前提 | 推得的 OCT 最坏运行时间 |
|---|---|
| $2^{o(N)}$ | $2^{o(k)}(n+2)^{O(1)}$ |
| $2^{O(N\log\log N/\sqrt{\log N})}$ | $2^{O(k\log\log k/(\log k)^{1/4})}(n+2)^{O(1)}$ |

这对应 [*After ETH* 第 13 节](https://arxiv.org/html/2612.03668v1#S13)提出的问题。第一个结论只需一个统一的确定性 3-SAT 判定算法，甚至不必知道它具体快了多少。接受 [OpenAI](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026) 或 [Anthropic](https://hexagonmath.org/pdf/2610.00577) 报告的固定宽度次指数计数结果，即可用“解数是否大于零”满足这一前提。

同样的时间界也适用于删边二分化，见证明第 10 节。要求被删顶点互不相邻的变体仍然没有由本推导解决。

## 为什么能绕开逐个枚举配色

逐个加入顶点。每当手里有一份删 $m=k+1$ 个点的可行方案 $W$，就尝试少删一个。记 $H=G-W$，它已经可以二染色。

1. **把问题变成割。** 假想恢复 $W$ 中 $r$ 个点，并给它们配好颜色。它们对 $H$ 的邻居提出两类要求，保持原色或翻转颜色。要用至多 $r-1$ 个删点把这两类要求隔开。把每种要求设为一个也允许删除的端点。删端点时可以直接删掉对应的恢复点，代价不会增加。
2. **锁定一份有用的解。** 假如能成功，考虑恢复点数最少的成功方案。它的最小割大小恰好为 $r-1$，且每个最小割都完全落在内部。利用[确定性割覆盖定理](https://arxiv.org/html/2609.29141v1)把网络缩到 $O(m^3)$ 个点，保留所有配色的最小割值。在缩小后的网络上选使源侧可达范围最小的最小割 $X$。算法无须知道该方案或 $X$。
3. **保住同一个割的小子集。** 从两端各建一张路径矩阵。源侧多加的顶点副本能排除割另一侧的点。另一张矩阵带一个形式变量 $z$，可以用在零点的消失阶区分割上的点和源侧的点。于是通过特定的消元顺序，能列出一个短名单，包含 $X$ 的每一个大小为 $j$ 的子集。核心论证见第 3–6 节。
4. **用小子集覆盖整个割。** 列到第 $b$ 层就停。对一个短的已知子集，统计各点在包含它的名单成员中出现的频率。取频率足够高的点组成候选区域。只要某个目标点还没被覆盖，就用它进一步筛选名单。每次筛选都把名单缩小一个大因子，所以在 $b$ 步内必能覆盖全部 $X$。算法通过遍历名单成员的子集实现这一过程，无须猜中目标点。
5. **交给小规模 SAT。** 每次只允许删 $W$ 和一个候选区域内的点。区域外的二分图连通块只需检查邻接要求两两相容，无须给每个点建变量。SAT 在原图上验解。

候选区域有 $2^{O(b\log(2m/b))}$ 个，每次 SAT 只需 $O(m^2/b)$ 个变量。取 $b$ 约为 $m/(\log m)^{1/4}$ 得到上表第二行。两端的路径矩阵依赖准多项式时间的匹配隔离，在缩小后的网络上只花 $2^{O(\log^2 k)}$ 时间。第一行的统一算法见第 9 节。

## Lean 证明入口

- [`OCT.Tape.vertex_time` 和 `OCT.Tape.edge_time`](OCT/Result.lean) 分别给出一个对所有输入都适用的程序。停机位就是有解与否的判定。有解时，顶点版输出删点集和着色，删边版输出删边集。
- [`CoverBound` 和 `SatBound`](OCT/OracleMachine.lean) 描述两项外部算法保证。主定理没有关于内部 OCT 执行成本的前提。
- [`OCT.general_graph`](OCT/Main.lean) 是早期的计费模型定理。[新的机器证明](OCT/TapeTheorem.lean) 采用了另一种实现，重算子式，并以整张图为单位重试。它独立证明停机步数上界，未声称旧程序的每笔计费都等于机器步数。

这是条件性的算法存在性定理。仓库没有附带满足前提的 SAT 和割覆盖程序，没有生成可供实际跑图的完整转移表。尚未经人工同行评审，实际性能和学术优先权也未确认。

## 复核

本机在仓库目录运行以下 PowerShell 命令。它会编译整个工程并检查主要定理的传递公理依赖。

~~~powershell
$env:Path = (Resolve-Path '.\.tools\lean-4.37.0-rc1-windows\bin').Path + ';' + $env:Path
lake build
~~~

在已安装 elan 的其他机器上，进入仓库后运行 `lake exe cache get` 和 `lake build`。不用手动安装其他数学库。[工具链](lean-toolchain)和 [Lake 清单](lake-manifest.json)锁定版本。本地的 `.tools` 和 `.lake` 不纳入 Git。

[核验入口](OCT.lean)只允许 Lean 标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。外部算法的性能前提写在定理参数里，与 Lean 公理是两件不同的事。

还可以把两个机器步数定理、输入单射、证书解码与它们的依赖导出，再让 Lean 内核从空环境重放。本机已用 PowerShell 7 和锁定的工具链完成以下检查。

~~~powershell
lake env leanexport OCT.Result -- OCT.Tape.vertex_time OCT.Tape.edge_time OCT.Tape.input_injective OCT.Tape.ValidOutput.positive OCT.Tape.EdgeValidOutput.positive > .tools/machine.ndjson
leanchecker --from-export .tools/machine.ndjson
~~~

本机重放返回 `Lean default kernel accepts the solution`。导出文件约 335 MB，留在本机，未纳入 Git。此检查使用 Lean 自身的内核。
