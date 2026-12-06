# 独立奇圈横截集的小图实验

[RunIndependent.lean](../RunIndependent.lean) 给普通 OCT 的区域公式加上独立性约束。对区域里每对相邻顶点 $u,v$ 加子句 $\neg d_u \lor \neg d_v$。实现遍历有序对，故无向边的约束会出现两次。变量表保持不变。区域外的顶点全部保留。

- `IOCT.RunIndependent.formula_width` 和 `formula_iff` 证明子句宽度至多为 3，且在两侧列表覆盖其顶点类型时，可满足性等价于区域内存在满足预算、独立性和着色延拓条件的赋值。预算按区域列表计数。
- `IOCT.RunIndependent.run` 取整个顶点集为区域，每个顶点恰好列一次，调用 [RunSAT](../RunSAT.lean) 的精确搜索。`run_sound` 证明返回的着色合法且删点数未超预算。`run_iff` 证明对所有有限编号简单图和预算，返回证书当且仅当独立 OCT 有解。

这两个判定方向都不需要复杂度假设。公式的变量数随图的顶点数增长，DPLL 搜索可能耗时指数级。这里没有证明按预算 $k$ 的次指数时间界。

## 复现

在项目根目录用 PowerShell 7 执行下列命令。Lean 工具链及依赖见[项目说明](../README.md)。

```powershell
lake build +RunIndependent
lake env lean --run RunIndependent.lean (Get-ChildItem independent-runs/examples/*.txt).FullName > independent-runs/results.jsonl
python independent-runs/check.py
```

输入首行给出 `n k`，其余每行给出一条无向边的两个端点，编号从 0 开始。[输出](results.jsonl) 每行对应一张图，`colors` 中的 `null` 表示删除，0 和 1 表示保留点的颜色。`elapsed_ns` 是构造答案的实测耗时。[Python 检查器](check.py) 对有解图逐边核验证书，对无解图枚举大小从 0 到 $\min(k,n)$ 的独立集并检查删点后的二分性。只枚举大小恰好等于预算的集合会漏解。

## 普通最小割会漏掉独立解

[预算 2](examples/gap-2.txt) 和 [预算 3](examples/gap-3.txt) 使用同一张图。边由四个三角形 $(0,3,5),(1,3,6),(0,4,7),(2,4,8)$ 和边 $34$ 组成。

大小至多为 2 的普通 OCT 只能是 $\{3,4\}$。如果删掉 0，还必须分别命中不相交的三角形 $(1,3,6)$ 和 $(2,4,8)$。如果保留 0，要用两个点命中四个三角形，就必须选 3 和 4。它们相邻，不能同时进入独立解。预算为 3 时，程序删掉 $\{4,5,6\}$。

也可以固定端点 $W=\{0,1,2\}$ 全部保留并同染为 1。其余每个顶点都与端点相邻，保留的必须染为 0。因而内部删点集要覆盖 $G-W$ 的每条边。$G-W$ 的二分两侧为 $P=\{3,7,8\}$ 和 $Q=\{4,5,6\}$。允许删路径端点时，覆盖所有边恰好等价于切断所有 $P$ 到 $Q$ 的路径。此时普通最小割的大小仍为 2，最小独立割的大小为 3。

其余样例涵盖空图、两个共顶点三角形（预算 0 和 1）及 $K_4$（预算 4 仍无解）。

[IOCT/Gap.lean](../IOCT/Gap.lean) 对这张 9 点图单独给出了 Lean 证明。`IOCT.Gap.unique_small` 证明普通最优解唯一，`ordinary_minimum` 与 `independent_minimum` 证明两个预算门槛。`interior_bipartite`、`fixed_iff_cut` 和 `cut_minimum` 证明固定端点做法和上述路径割的对应及其门槛。

## 端点是否可删

上例有两个端点集，集合内的点可以删除。另一种常见约定是给定两个不同的顶点 $s,t$，都不许删。对于二分图，若不限制删点数，`IOCT.Gap.pinned_singletons` 证明这种独立割存在当且仅当 $s,t$ 不相邻。相邻时直接相连的边无法切断，否则删掉 $N(s)$ 就能孤立 $s$，二分性保证 $N(s)$ 独立。

边上的状态相容关系即使构成 $C_6$，一般列表同态问题的 NP 完全性也不能直接推出每种端点约定下的独立割问题都 NP 完全。还需要证明所需列表能由相应输入的约束实现。上面的邻域构造没有保证删点数不超过给定预算。
