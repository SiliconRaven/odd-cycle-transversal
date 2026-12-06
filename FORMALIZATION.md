# 怎样复核这份证明

从 [OCT/Result.lean](OCT/Result.lean) 中的 `OCT.Tape.vertex_time` 和 `OCT.Tape.edge_time` 读起。图用编号顶点的对称、无自环邻接表表示。`GraphInput.ofGraph_eq` 证明任意这样的有限简单图都可以原样表示。删点条件直接使用 mathlib 的 `SimpleGraph.induce` 与 `IsBipartite`。

## 主定理的量词

先固定两台外部机器及其性能保证，再得到一台有限控制、固定带数的确定性机器 $M$、一个多项式次数 $d$ 和一个函数 $g$。这同一组 $M,d,g$ 适用于所有图、顶点数 $n$ 和预算 $k$。机器首次停机时返回的布尔值为真，当且仅当实例有解。用 $t$ 表示首次停机前的转移次数。

$$t\le (n+2)^d2^{g(k)},\qquad \lim_{k\to\infty}g(k)/k=0.$$

若 3-SAT 指数是 $O(N\log\log N/\sqrt{\log N})$，还得到 $g(k)=O(k\log\log k/(\log k)^{1/4})$。速率函数采用自然对数，常数不依赖输入。小输入上的具体指数可以较大。

## 外部前提

[OracleMachine.lean](OCT/OracleMachine.lean) 给出有限转移表、固定数目的纸带、输入编码和首次停机定义。两种输入编码都证明了单射和长度上界。

- `CoverBound` 要求一台机器在多项式时间内输出一个集合，包含指定的两组端点，并对每对端点子集含有某个最小割。集合大小至多为端点总数三次方的常数倍。割允许删除端点。这是 [Koana–Kumabe 定理 1.2](https://arxiv.org/html/2609.29141v1) 的接口。[Preprocess.lean](OCT/Preprocess.lean) 将它转成原图的预处理。
- `SatBound` 要求另一台机器在输入长度的多项式乘以 $2^{f(N)}$ 的步数内，正确判定宽度至多 3、所有 $N$ 个变量均出现的公式。主定理还要求 $f(N)/N\to0$ 或上述定量速率。只需判定可满足性。[TimedSAT.lean](OCT/TimedSAT.lean) 从同一台机器构造限时调用。

没有把 OCT 可解性、名单性质或 OCT 的时间界设为前提。也没有在这个工程中重证或实现外部的割覆盖和 SAT 论文。匹配隔离、路径矩阵和选列都在项目内证明。

## 机器步数证明

`Clock.First` 要求第 $t$ 步观察到停机，且每一步 $j<t$ 都未停机。`OracleMachine.step` 仅按有限控制状态和各带当前符号查固定转移表。每条带一次最多移动一格。程序对输入的唯一访问是初始带上的比特。

| 核验重点 | Lean 入口 |
|---|---|
| 固定程序与每步计数 | [Stack.Exec](OCT/Stack.lean)、[Computes.machine](OCT/TapeCompiler.lean)、[Poly.simulate](OCT/TapeSimulate.lean) |
| 组合与循环中的长度界 | [TapePoly](OCT/TapePoly.lean)、[TapeLoop](OCT/TapeLoop.lean)、[TapeWhile](OCT/TapeWhile.lean) |
| 算术、图预处理与确定性矩阵 | [TapePolynomial](OCT/TapePolynomial.lean)、[TapeNetwork](OCT/TapeNetwork.lean)、[TapeLabel](OCT/TapeLabel.lean)、[TapeTransfer](OCT/TapeTransfer.lean) |
| 保住同一个割的所有小子集 | [TapeSelection](OCT/TapeSelection.lean)、[TapeLayers](OCT/TapeLayers.lean)、[TapeCatalogue](OCT/TapeCatalogue.lean) |
| 生成区域、构造公式、限时求解和恢复见证 | [TapeValid](OCT/TapeValid.lean)、[TapeCNF](OCT/TapeCNF.lean)、[TapeSAT](OCT/TapeSAT.lean)、[TapeRegionList](OCT/TapeRegionList.lean) |
| 有界试验及其正确性 | [TapeCompress](OCT/TapeCompress.lean)、[TapePass](OCT/TapePass.lean) |
| 二进制输入、统一调度、首次停机时间 | [TapeAdaptive](OCT/TapeAdaptive.lean)、[TapeRate](OCT/TapeRate.lean)、[TapeTheorem](OCT/TapeTheorem.lean)、[TapeSize](OCT/TapeSize.lean) |
| 停机判断、证书解码和删边归约 | [TapeDecision](OCT/TapeDecision.lean)、[TapeCodec](OCT/TapeCodec.lean)、[TapeEdge](OCT/TapeEdge.lean) |

`Stack.Poly` 要求存在一个固定的有限栈程序，以输入比特串长度的固定次多项式为步数上界。[编译证明](OCT/TapeCompiler.lean)把它变成固定转移表。形式推导中的见证、实数速率、截止时间和经典选择都没有增加运行时的输入。即使一个中间对象用不可计算的数学定义描述，证明其编码满足 `Poly` 仍须给出程序存在性证明。输出寄存器按最后发出的位在前存储。`decision_first` 让最后发出的位也成为停机判断，不增加转移次数。

机器版在每次试验中固定参数和 SAT 时限，重做所有图前缀。它使用重新计算子式的选列法，可以用不同顺序打破平局。预算检查采用截断运算，SAT 补齐使用恒真子句。它只要求得出同等有效的答案，因而可以独立推导时间，不需要证明它逐步复现旧的 `OCT.solve`。两项机器定理均不含 `OCT.work`。

## 基础归约的逐节索引

| 手稿 | 建议检查的定理或模块 | 在推导中的作用 |
|---|---|---|
| §2 | [Network](OCT/Network.lean)、[Torso.canonical](OCT/Torso.lean)、[Closure](OCT/Closure.lean) | 选恢复点最少的成功方案，得到大小恰为 $r-1$ 的内部割。缩图保留所有相关割值，解可以还原到原图。 |
| §3–4 | [Paths.matchable_iff_le_blocker](OCT/Paths.lean)、[Isolation.universal](OCT/Isolation.lean)、[Matching](OCT/Matching.lean) | 将挡路所需顶点数转成匹配判据，构造整数标号使所有相关子式同时正确。 |
| §5 | [Separation.decay](OCT/Separation.lean)、[Transfer.tests](OCT/Transfer.lean)、[Transfer.poly_tests](OCT/PolyTransfer.lean) | 即使反向输入在零点有极点，仍能检测规范割的任意子集。整数多项式分子给出相同的测试。 |
| §6 | [Selection.pivots_spec](OCT/Selection.lean)、[Shadow.layer_spec](OCT/Shadow.lean)、[Layers.layer_eq](OCT/Layers.lean) | 正则组合不能替代被单独检测到的列。迭代保住同一份割的每个小子集，整数算法与域上的算法一致。 |
| §7 | [Dimension](OCT/Dimension.lean)、[Regions.build_spec](OCT/Regions.lean)、[Peeling.build_spec](OCT/Peeling.lean) | 两种覆盖构造均有证明，实际归约采用频率法。 |
| §8 | [CNF](OCT/CNF.lean)、[Counter](OCT/Counter.lean)、[SatSearch](OCT/SatSearch.lean)、[Solver.queries_spec](OCT/Solver.lean) | 原图上的区域可行性等价于小公式可满足。证明宽度、变量数、判定调用数和解的恢复。 |
| §9 | [Iterative](OCT/Iterative.lean)、[Adaptive](OCT/Adaptive.lean)、[Qualitative.oct](OCT/Qualitative.lean)、[Fixed.oct](OCT/Quantitative.lean) | 在一般图上逐点压缩。定量界可直接选参数，定性界无需知道 SAT 收敛速度。 |
| §10 | [EdgeTheorem](OCT/EdgeTheorem.lean) | 从原图的边集合构造并解码 OCT 实例，保持预算和指数。 |

## 基础实现与手稿的差异

1. 用 Hall 定理直接证明挡路集合与匹配之间的关系，省去单独构造不相交路径族。匹配隔离采用有限域上的游走计数与长度翻倍。整数插值采用不除以分母的拉格朗日因子和整除论证。
2. 用乘性赋值 $v$ 表示消失阶。$v(x)\le1$ 表示正则，$v(x)<1$ 表示在零点消失。取**赋值最大**的非零主元，正好对应手稿里取**消失阶最小**的主元。在源侧取赋值最大的坐标即可证明反向响应衰减。
3. [Scan](OCT/Scan.lean) 逐层生成并去重单项式。[Coefficients](OCT/Coefficients.lean) 保存每层的系数表。[Determinant](OCT/Determinant.lean) 用无除法的 Bird 算法算行列式。[Bareiss](OCT/Bareiss.lean) 用整数多项式的精确除法消元。稠密系数按次数从低到高存放。
4. 频率阈值取 $B=\lfloor100m^2/b^2\rfloor+1$。比上取整最多大 1。区域大小满足 $b|J|\le101m^2$。使用逐列进位的预算电路，每个区域点或边界点最多用 23 个变量，含三态指示位和辅助位。
5. [Race](OCT/Race.lean) 依次尝试整数预算 $t=1,2,\ldots$ 和参数下标 $i$。若这次构造规模超预算就跳过，否则每个 SAT 调用至多执行 $t$ 步。超时与确定无解分别编码。最早成功预算的任意固定次多项式仍保留所需的渐近界。这个办法允许在具体代码中避免中断一整个归约。

## 早期实现的计费模型

[AdaptiveCost.solveWork](OCT/AdaptiveCost.lean) 沿算法实际选择的前缀、预算和区域计算成本。它包含未成功的尝试。局部计费包括矩阵与整数的位长、循环次数、表项访问和输出存储。部分基本操作和内存访问使用明确写出的保守收费公式。给定这些定义，Lean 证明了整体上界，而没有假设归约自身具有多项式或次指数运行时间。

| 成本 | 证明入口 |
|---|---|
| 定宽逐位算术、读写、排序 | [BitWork](OCT/BitWork.lean)、[Trace](OCT/Trace.lean) |
| 匹配标号、矩阵分子、系数表 | [IsolationCost](OCT/IsolationCost.lean)、[WeightCost](OCT/WeightCost.lean)、[CoeffCost](OCT/CoeffCost.lean) |
| 消元过程中每个分子与分母的位长 | [Minors.Reached.bounded](OCT/Minors.lean)、[BareissCost](OCT/BareissCost.lean) |
| 候选名单与区域生成，包括重复计算 | [LayerCost](OCT/LayerCost.lean)、[RegionCost](OCT/RegionCost.lean)、[BuildCost](OCT/BuildCost.lean) |
| 预算预检查、SAT 调用与调度 | [Preflight](OCT/Preflight.lean)、[Fuel](OCT/Fuel.lean)、[RegionSearch](OCT/RegionSearch.lean)、[IterativeCost](OCT/IterativeCost.lean) |
| 外部机器执行轨迹 | [OracleCalls.actual_le](OCT/OracleCalls.lean) 将实际转移步数、停机检查次数、输入编码长度及输出解码预算之和界在总工作量内。包括重复调用和超时。 |
| 指数上界与极限 | [Rates](OCT/Rates.lean)、[Quasi](OCT/Quasi.lean)、[Premises](OCT/Premises.lean) |

[早期主定理](OCT/Main.lean) 的上界针对这些计费公式。新的[机器步数定理](OCT/Result.lean)直接以另一种实现的停机步数为上界对象。仓库仍未认证 Lean 编译器生成的机器码，也没有把外部论文中的具体机器接入。

## 工具与许可

锁定 Lean 4.37.0-rc1、mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8。核对了各仓库锁定版本的 LICENSE 文件。mathlib、batteries、Qq、aesop、proofwidgets、importGraph、LeanSearchClient 和 plausible 为 Apache-2.0。Cli 为 MIT。依赖和缓存不提交到版本库。
