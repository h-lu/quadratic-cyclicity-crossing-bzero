# 定理 1 的阶段内核复验

核验日期为 2026 年 12 月 20 日。该快照只包含定理 1 阶段的成果。原稿和量词详见 [定理表](../THEOREMS.md)。快照的 `formalization` 目录经 Git 归档展开至空目录，只复用锁定的外部依赖包和工具链。运行 `./check.sh --clean` 退出码为 0。完整本地日志的 SHA256 为 `7e59cc5cb8da8ceaf3d5cc7a534c4807ad7cf57e140b6f2c15a7a7a070ae4d72`。编译时间及警告可使重新生成的日志摘要不同。

当前源码的复验命令见 [README](../README.md)。以下摘录仅对应早期快照。

## 验收日志摘录

`Audit.lean` 对每个 `CrossZero` 模块的每个声明（含私有声明）追溯依赖，拒绝在本地模块中增加公理，并逐条检查所得公理集。`leanchecker --fresh --verbose CrossZero` 随后独立重放。

```text
Verified all 946 FourCycles sources, including 8 patched for Lean 4.36.
Build completed successfully (10902 jobs).
Verified 11089 declarations in 758 modules, axiom union [propext, Classical.choice, Quot.sound]
'CrossZero.zero_sharp_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.fixed_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.uniform_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.cyclicity_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.fixed_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.fixed_bases' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem1_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying CrossZero with --fresh
CrossZero compiled, axiom audit passed, fresh kernel replay passed.
```
