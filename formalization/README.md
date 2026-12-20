# Cross B=0 的独立 Lean 4 形式化

对应冻结版 `cross-bzero-56p-final-20261219` 的全部六条正式定理。总入口为 [CrossZero.lean](CrossZero.lean)，合取声明为 [`CrossZero.main_theorems`](CrossZero/PaperWitness.lean#L63-L65)。[逐条量词和证明对应表](THEOREMS.md) 给出原场、球面管、重数、每条定理及对应的轨道版本。[复用清单](REUSE.md) 和 [源文件散列及选段](reuse-sources.tsv) 记录代码来源、版本、许可证及适用范围。

| 论文 | 无附加前提的证明 | 可以直接检查的加强声明 |
|---|---|---|
| 1，统一局部锐界与三个固定基点情形 | [`theorem1`](CrossZero/TheoremOne.lean) | [`theorem1_orbits`](CrossZero/RealizingOrbits.lean) 给出 2、3、3 及保持原 x² 系数的整列达界场 |
| 2，五行投影表 | [`theorem2`](CrossZero/TheoremTwo.lean) | [`theorem2_orbits`](CrossZero/RealizingOrbits.lean) 按给定序列选出同场全部双曲环 |
| 3，一次固定扰动下的分岔 | [`theorem3`](CrossZero/TheoremThree.lean) | [`theorem3_orbits`](CrossZero/PathFamily.lean) 在同一管内追踪同宿出生、穿零、外两环折叠 |
| 4，系数距离与整轨距离 | [`theorem4`](CrossZero/TheoremFour.lean) | [`theorem4_orbits`](CrossZero/PaperWitness.lean) 从三个互异极限环推出最终双曲且穷尽 |
| 21，唯一三重环 | [`theorem21`](CrossZero/TheoremTwentyOne.lean) | [`theorem21_passages`](CrossZero/CuspPassages.lean) 同时给出首次通行方程与实际轨道唯一性 |
| 25，两种精确半径 | [`theorem25`](CrossZero/TheoremTwentyFive.lean) | [`theorem25_orbits`](CrossZero/PaperWitness.lean) 在两个闭球中选出达到最大值的场和全部环 |

所有名字在 `CrossZero` 命名空间内。[`N_by_returns`](CrossZero/ReturnCount.lean) 以同一二次场的首返位移零点阶计算 N。计数只限制整条周期轨在开球面管内。本文工作范围限于上述论文的局部定理。

六条主定理按论文编号对应。证明中使用了辅助引理，但不主张论文每条引理均有单独的形式化证明。

## 复验

此前对最终全库的本地独立复验中途停止。发布准备时，[公开工作流](../.github/workflows/lean.yml) 尚未运行。早期各阶段的结果只适用于当时的源码快照。

在本目录使用 Elan、Bash、Python 3、GNU grep、GNU coreutils 和 patch。工具链由 [lean-toolchain](lean-toolchain) 锁定为 Lean 4.36.0。[lake-manifest.json](lake-manifest.json) 固定 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 及全部传递依赖。

```sh
sha256sum --check --strict --quiet reports/lean-sources.sha256
export LEAN_NUM_THREADS=2
lake exe cache get
./check.sh --clean
```

工作流由 `workflow_dispatch` 手动启动，限制为两个 Lean 工作线程，只下载直接导入的 Mathlib 模块及其依赖的缓存。上面的本地命令获取完整 Mathlib 缓存。两者运行相同的 [check.sh](check.sh)，任何一步失败都返回非零退出码。

1. `python3 vendor/check.py` 检查 FourCycles 许可证、946 份源码及 8 处文件适配。脚本随后扫描两个库的占位符和禁用机制。仅做离线源码检查可运行 `./check.sh --sources-only`。
2. `lake clean CrossZero` 清理本包的编译产物，`lake build CrossZero` 从源码编译总入口及其导入的两个库。
3. `lake env lean Audit.lean` 检查所有本地和随附的证明模块均已导入，拒绝新增公理，并逐条检查公开及私有声明的传递公理依赖。仅允许 `propext`、`Classical.choice`、`Quot.sound`。
4. `lake env lean reports/Dependencies.lean` 从内核中的类型和证明项重新追踪依赖，检查合取声明到六个证明的引用路径，以及各证明使用的关键引理。
5. `lake env leanchecker --fresh --verbose CrossZero` 用工具链自带的 Lean 内核，从空环境重放总入口及其导入的声明。

[公理报告](reports/axioms.txt) 和 [引用路径](reports/dependencies.txt) 是第 3、4 步的已有输出。运行时直接检查构建结果。用 `lake env lean reports/Statements.lean` 可打印[定理类型及其定义](reports/statements.txt)。其中 `⋯` 表示显示时省略的证明项。

## 可选的外部检查器

```sh
python3 check_export.py
```

[脚本](check_export.py) 通过锁定工具链的 `leanexport` 导出 21 个指定结论及其全部证明依赖，检查目标齐全且具有证明项，逐一调用工具链随附的五个检查器。可用 `python3 check_export.py --only paranoid nanoda` 选取其中两个。导出与日志仅保存在本机新建的 `build/export-*` 目录中。脚本依赖已经编译好的本项目，基础验收仍以 `./check.sh --clean` 为准。

早期阶段的记录分别对应 [定理 1](reports/theorem1.md)、[定理 3](reports/theorem3.md)、[定理 2](reports/theorem2.md)、[定理 25](reports/theorem25.md)、[定理 4](reports/theorem4.md) 和 [定理 21](reports/theorem21.md)。各阶段的模块数和散列随新增证明变化。
