# 定理 21 的证明与阶段核验

对应冻结版 [第 39 页](../../output/pdf/crossing.pdf#page=39) 和 [uniquecusp.tex](../../paper/uniquecusp.tex#L13)。[最终证明](../CrossZero/TheoremTwentyOne.lean) 是 `CrossZero.theorem21 : CrossZero.Theorem21`。关于原场和任意正则递增坐标的加强声明为 [`CrossZero.theorem21_passages`](../CrossZero/CuspPassages.lean)。全库复验范围见 [README](../README.md)。

## 哪些条件需要证明

对每个足够小且投影表取值为 3 的三元组 x=(B,k,α)，在同一个小系数邻域和高度下界下求 y=(b,δ,Q)。求解条件只有正则上转点、两侧首次到达底截面，以及 f=D=∂zD=0。`theorem21_passages` 对所有 d>0 和在 z 附近导数为正的坐标 Q=χ(z) 同时给出这些条件与 y=g(x) 的等价性。

* [Arrival.lean](../CrossZero/Arrival.lean) 用原场及反向场的首次正时间到达定义两侧落点。`Params.high_open` 从高转点闭合推出两侧横截和通行的开性。[CuspFlight.lean](../CrossZero/CuspFlight.lean) 通过轨道唯一性把解析解算子与实际到达点对齐。
* [CuspBox.lean](../CrossZero/CuspBox.lean) 的 `RankedHigh`、`ClosedHigh`、`AnchorCount` 是 [`Cusp.assemble`](../CrossZero/CuspGoal.lean) 的三个输入。最终证明依次提供 [`Cusp.ranked_high`](../CrossZero/CuspRanked.lean)、[`Cusp.closed_high`](../CrossZero/CuspClosed.lean)、[`Cusp.anchor_count`](../CrossZero/TheoremTwentyOne.lean)。三项的引用路径可在 [dependencies.txt](dependencies.txt) 查询。
* 在参考路径 (B,k,α)=(0,−h²,h) 上，[AnchorRectangle.lean](../CrossZero/AnchorRectangle.lean) 和 [AnchorRoot.lean](../CrossZero/AnchorRoot.lean) 给出局部唯一解。[AnchorCapture.lean](../CrossZero/AnchorCapture.lean) 证明范围内每个候选解都落在同一矩形内。结合非奇异性、闭包边界排除和切片连通性推广到整个三环区。
* [CuspPhysical.lean](../CrossZero/CuspPhysical.lean) 从真实高周期轨的重数至少为三反推方程，唯一性包括参数对和整条轨道像。[`Cusp.Cycle`](../CrossZero/CuspCycle.lean) 给出隔离性、恰好三重、实际最大高度以及仅变 b、δ 的三双曲环分裂。[`Cusp.Cycle.returns`](../CrossZero/PaperWitness.lean) 把重数还原成每个横截直线上的真实首返阶。选取函数 g 在所述每个基点实解析，三重环的球面 Hausdorff 距离趋于零。

## 早期快照

以下两次均从空目录解包，接入锁定的外部依赖包后运行 `./check.sh --clean`，退出码均为 0。各自只覆盖当时已经存在的声明。表中的数字只计 CrossZero 自身的模块和声明记录。

| 阶段 | 模块 | 记录 | 复验范围 |
|---|---:|---:|---|
| `cusp-rank` | 992 | 13,902 | 高三重解的横向秩和非奇异性 |
| `cusp-closed` | 1,020 | 14,185 | 另含有限鞍点与无穷远两种闭包边界的排除 |

| 本机文件 | SHA-256 |
|---|---|
| `build/cusp-rank-sources.tar` | `ee0c738f4e47ea03783a51a28c69a2575b2000991674b10757f9bc0075d93662` |
| `build/cusp-rank-clean.log` | `268e271a498e093966c09511008b6c609b0bd06bcd6a2d001850b61eff119ef9` |
| `build/cusp-closed-sources.tar` | `e23e51690f8501c988b9ef68da54da3ceb0c50def1deecfe45584c53851c055f` |
| `build/cusp-closed-clean.log` | `2292449f4272e5f9596b776a7569151bb464c07ddfcee74d00e8555b796b6d9b` |

可在 `formalization` 目录运行 `lake env lean reports/Statements.lean` 和 `lake env lean Audit.lean` 回读 [完整声明](statements.txt) 与 [公理报告](axioms.txt)。
