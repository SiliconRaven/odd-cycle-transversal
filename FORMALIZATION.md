# 怎样复核这份证明

从 [OCT/Unconditional.lean](OCT/Unconditional.lean) 中的 `OCT.vertex_subexponential` 和 `OCT.edge_subexponential` 读起。它们不接受任何参数，直接断言存在机器、次数和速率函数。[OCT.lean](OCT.lean) 在编译时检查两条定理及其两项关键依赖的最外层量词，并检查传递公理。

## 主定理的量词

存在一个固定有限程序 $M$、固定多项式次数 $d$ 和非负函数 $g$，对所有顶点数 $n$、无向简单图和二进制预算 $k$，$M$ 首次停机时输出正确的判定位。图的输入是按行排列的邻接矩阵，对称且对角线全为零。`GraphInput.ofGraph_eq` 证明任何有限编号简单图都能原样表示。删点目标使用 mathlib 的 `SimpleGraph.induce` 和 `IsBipartite`。

$$t\le(n+2)^d 2^{g(k)},\qquad g(k)/k\to 0,\qquad
g(k)=O\left(\frac{k(\log\log k)^{3/2}}{(\log k)^{1/4}}\right).$$

$t$ 是首次停机前的实际转移次数。删点、删边各有一个定理，相应机器和常数可以不同。

## 如何去掉两个前提

[OCT/Result.lean](OCT/Result.lean) 保留带参数的归约。现在调用它所需的参数都能由以下证明提供。

| 需要的结论 | 证明 |
|---|---|
| 统一的次指数 SAT 判定机 | [SatCodec](OCT/SatCodec.lean) 将有序子句转换到 CSLib 并证明可满足性和变量数不变。[NativeMachine](OCT/NativeMachine.lean) 编译底层转移。[SatBridge.exists_interpolation](OCT/SatBridge.lean) 使用已证明的 [CSLib Frontier 精确计数结果](https://github.com/cslib-community/cslib-frontier/blob/225558fa01522cc77217ded9ca1f576067756409/CslibFrontier/Computability/Complexity/FineGrained/CountingNativeModelCount.lean)，检查计数是否为正。 |
| 给所有活跃端点对同时保留某个最小割 | [Cubic.exists_cover](OCT/Cubic.lean) 给出多项式时间机器和大小至多 $3(\lvert S\rvert+\lvert T\rvert)^3$ 的覆盖集。 |
| SAT 速率到 OCT 速率 | [InterpolationRate](OCT/InterpolationRate.lean) 用 $2^i$ 约为 $(\log k)^{1/4}/\sqrt{\log\log k}$ 的调度下标证明上界。算法不需要知道这个下标。 |

确定性割覆盖采用 [Koana–Kumabe](https://arxiv.org/html/2609.29141v1) 的思路，在有理数上用连续二次幂采样。下面按依赖顺序列出新证明。

1. [FoldDet](OCT/FoldDet.lean)、[Fold](OCT/Fold.lean) 证明窗口行列式非零及匹配下的列独立性。[FoldMatching](OCT/FoldMatching.lean) 证明小阻挡集带来的秩上界。
2. [FoldSpace](OCT/FoldSpace.lean) 把列屏蔽前后的秩差转为坐标子空间在商空间里的维数。[Private](OCT/Private.lean) 和 [PrivateRank](OCT/PrivateRank.lean) 证明三重张量上的维数测试保留所有必选点，而且名单足够短。
3. [Essential](OCT/Essential.lean)、[EssentialBypass](OCT/EssentialBypass.lean) 证明绕过一个非必选点之后，所有活跃端点对的最小割值仍然正确。每步重新计算名单。
4. [TapeRank](OCT/TapeRank.lean)、[TapeCubic](OCT/TapeCubic.lean) 和 [EssentialMachine](OCT/EssentialMachine.lean) 实现秩计算、名单生成和绕过循环，导出同一程序对任意输入的机器时间界。

**量化强度有区别。** 接入的 SAT 证明中指数为 $O(N(\log\log N)^2/\sqrt{\log N})$。早期有条件归约在更强的 SAT 速率下给出 $O(k\log\log k/(\log k)^{1/4})$ 的指数。本次无条件定理明确使用 $(\log\log k)^{3/2}$。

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

[早期主定理](OCT/Main.lean) 的上界针对这些计费公式。新的[机器步数定理](OCT/Result.lean)直接以另一种实现的停机步数为上界对象。无条件定理使用这套机器时间证明。运行样例采用另一套能在小图上执行的搜索程序。[判定一致性](RunAgreement.lean)只比较答案。未认证 Lean 编译器生成的机器码。

## 工具与许可

锁定 Lean 4.37.0-rc1、mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8。核对了各仓库锁定版本的 LICENSE 文件。mathlib、batteries、Qq、aesop、proofwidgets、importGraph、LeanSearchClient 和 plausible 为 Apache-2.0。Cli 为 MIT。新增的 cslib-frontier 225558fa01522cc77217ded9ca1f576067756409 和 cslib 5d861be63267a0680e6123f6a0e90a56b4c9fc22 均为 Apache-2.0，锁定版本中的其他依赖与原清单一致。依赖和缓存不提交到版本库。
