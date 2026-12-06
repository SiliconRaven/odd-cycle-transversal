# Lean 证明进度

目标是把一般图 OCT 到 3-SAT 的归约与最坏时间界连接起来。SAT 时间界及引用的外部定理必须明确列作前提。不得以复杂度结论本身为前提。各模块用 Lean 4.37.0-rc1 和锁定的 mathlib 版本编译，合入后统一用 `lake build` 检查。

## 第一批工作

| 分支 | 文件 | 待证接口 |
|---|---|---|
| main | OCT/Shadow.lean | 分离测试到系数列，再到子集名单 |
| lean/selection | OCT/Selection.lean | 选列算法、正则组合及检测列不可删除 |
| lean/separation | OCT/Separation.lean | 线性条件和反向矩阵方程推出目标点分离 |
| lean/paths | OCT/Paths.lean | 列替换、匹配与路径矩阵的行独立性 |
| lean/network | OCT/Network.lean | 最少恢复方案、内部最小割与额外路径 |
| lean/cnf | OCT/CNF.lean | 区域内三态变量及连通块相容性 |
| lean/counter | OCT/Counter.lean | 线性大小的预算约束及宽度 3 的门编码 |
| lean/rates | OCT/Rates.lean | 定量界及统一的次指数渐近界 |
| lean/matching | OCT/Matching.lean | 从匹配隔离到保持全部子式的整数标号 |

代数模块统一采用域 K 的乘性赋值 v。正则表示 v(x) ≤ 1，在零点消失表示 v(x) < 1。小子集使用 Finset。核验每段时检查前提、输出、可计算性和公理依赖。各文件在单独分支提交，主分支负责衔接、工程清单和文档。
