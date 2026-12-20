# 定理 3 的阶段内核复验

## 整条鞍环的构造

1. [LoopPast.lean](../CrossZero/LoopPast.lean) 用鞍点出射轴的运动构造半轨。[Reclock.lean](../CrossZero/Reclock.lean) 和 [LoopClock.lean](../CrossZero/LoopClock.lean) 处理原时间及整段轨道像，保证负时间可以延伸到负无穷。
2. [LoopTransit.lean](../CrossZero/LoopTransit.lean) 恢复通行段的整个像。[LoopCover.lean](../CrossZero/LoopCover.lean) 对两方向的近似分别控制扩张坐标的范围和收缩坐标的宽度。[LoopLanding.lean](../CrossZero/LoopLanding.lean) 和 [LoopBoth.lean](../CrossZero/LoopBoth.lean) 证明两侧的极限出口都能真实到达底截面。
3. [LoopPair.lean](../CrossZero/LoopPair.lean) 从同一批闭轨的首次到达高度相等推出两条极限半轨在同一点相遇。[LoopBirth.lean](../CrossZero/LoopBirth.lean) 在负分界处应用这一结论。拼接出的全时间单射解的两端都趋于该上鞍点，鞍点加入后得到紧致的整环。[LoopDiagram.lean](../CrossZero/LoopDiagram.lean) 证明外支趋于整环，并从周期轨计数中排除该环。
4. [PathFamily.lean](../CrossZero/PathFamily.lean) 在早期快照之后增加了 `theorem3_orbits`。对所有充分小的 h>0，可选定 δ(h)、两个分界值和统一误差 ξ(h)→0。每一场的内外嵌套用平面补集的有界连通分支定义，轨道追踪用原球面距离。分支阶数与折叠阶数由 `Transition.Diagram.returns` 给出。加强声明见[定理表](../THEOREMS.md)。

## 早期整环快照

2026 年 12 月 21 日（东京时间）完成。`CrossZero.theorem3` 由同一原场的两条半轨、整环极限和实际首返折叠构成。每个扰动只沿 B 变化，其他四个系数保持不变。此快照同时复验了定理 1，尚未包括后续的定理 2 证明。

本地快照为 `build/thm3-sources.tar`。从空目录展开全部源文件，复用锁定的外部依赖包和工具链，未复制本项目的编译产物。执行 `./check.sh --clean` 退出码为 0。下列 SHA256 对应本次复验，重新运行时日志可能因编译时间和警告顺序而变化。

| 文件 | SHA256 |
|---|---|
| `build/thm3-sources.tar` | `8d88a734993a0f2d4587beb9edbe21e55478295aa32d30f87f5aa11833a36d0b` |
| `CrossZero/TheoremThree.lean` | `148b3579b377dbe707f83246677aaa9ebac82a7718343a7682779ddc297df95e` |
| `CrossZero.lean` | `6366ad802cd452715d778cacfe26403783a78365461d356c98d74e88b412857c` |
| `Audit.lean` | `ff491403364884b261d623a0c8ba56a4115e997d4c54bf6ea5523b83c8622520` |
| `build/thm3-clean.log` | `f790a80d7d75cf3ae818f02dcdb38dbe6f595959137144fcbc76d0efbf51039f` |

当前源码的复验命令见 [README](../README.md)。以下摘录仅对应早期快照。

## 日志摘录

```text
Verified all 946 FourCycles sources, including 8 patched for Lean 4.36.
Build completed successfully (11032 jobs).
Verified 11862 declarations in 823 modules, axiom union [propext, Classical.choice, Quot.sound]
'CrossZero.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Transition.Setup.Route.birth_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Transition.realizations' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem3' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying CrossZero with --fresh
CrossZero compiled, axiom audit passed, fresh kernel replay passed.
```
