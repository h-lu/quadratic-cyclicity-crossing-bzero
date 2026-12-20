# 定理 2 的阶段内核复验

2026 年 12 月 21 日（东京时间）完成。该快照同时包含定理 1、2、3，定理 2 的五行上界和达界均包含在验收范围内。

本地快照为 `build/thm2-sources.tar`。从空目录展开全部源文件，复用锁定的外部依赖包和工具链，未复制本项目的编译产物。执行 `./check.sh --clean` 退出码为 0。下列 SHA256 对应本次复验，重新运行时日志可能因编译时间和警告顺序而变化。

| 文件 | SHA256 |
|---|---|
| `build/thm2-sources.tar` | `70698220491e06af763f6fa72deccbd302b65f7f7aad817b88e45fc5c424eea9` |
| `CrossZero/TheoremTwo.lean` | `8fa8fe26ab8686474def433ebf253931852036865d4618f66e7d947b1ed5c567` |
| `CrossZero.lean` | `f5341844ed21d90bfd37802011bbe876507c95e8c0efec66834e61f13185b95c` |
| `Audit.lean` | `200a77e6a527d4b5f9f978baafb04711b3f02787df5794ab8d60f5cc8b349f88` |
| `build/thm2-clean.log` | `8f70e8a58cf3a61dfa2f10c1f9efcf96454169479037ff4fd6d0e0833199673d` |

当前源码的复验命令见 [README](../README.md)。以下摘录仅对应早期快照。

## 日志摘录

```text
Verified all 946 FourCycles sources, including 8 patched for Lean 4.36.
Build completed successfully (11112 jobs).
Verified 12177 declarations in 863 modules, axiom union [propext, Classical.choice, Quot.sound]
'CrossZero.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Realization.four_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Mixed.triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Mixed.projection_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying CrossZero with --fresh
CrossZero compiled, axiom audit passed, fresh kernel replay passed.
```
