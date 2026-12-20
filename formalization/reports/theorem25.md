# 定理 25 的阶段内核复验

2026 年 12 月 21 日（东京时间）完成。该快照包括定理 1、2、3 和 25。

本地快照为 `build/thm25-sources.tar`。从空目录展开全部源文件，复用锁定的外部依赖包和工具链，未复制本项目的编译产物。执行 `./check.sh --clean` 退出码为 0。下列 SHA256 对应本次复验，重新运行时日志可能因编译时间和警告顺序而变化。

| 文件 | SHA256 |
|---|---|
| `build/thm25-sources.tar` | `74af5ab4f903f35d322f644b5868e9a3950acddf6166315bf96b776b7312f872` |
| `CrossZero/TheoremTwentyFive.lean` | `2f35ddbcc4c6b7d92128ef9cae63286b2b9ebebf7aab7681458f3e2c3d4c35c1` |
| `CrossZero.lean` | `4d6959b970e88167ec460a111dbe7d4975bafade319f803b51e78cd27dc8a649` |
| `Audit.lean` | `eb80c8a4195cee043b515648a6548a44fd27beca971fc00e93bcfa6244862c8c` |
| `build/thm25-clean.log` | `cecac181fb08614644033a234582c09ce595a1a55c6b2322089dfe0dbf8c2055` |

当前源码的复验命令见 [README](../README.md)。以下摘录仅对应早期快照。

## 日志摘录

```text
Verified all 946 FourCycles sources, including 8 patched for Lean 4.36.
Build completed successfully (11168 jobs).
Verified 12711 declarations in 891 modules, axiom union [propext, Classical.choice, Quot.sound]
'CrossZero.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Radius.exact_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Radius.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Radius.fixed_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Radius.free_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem25' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying CrossZero with --fresh
CrossZero compiled, axiom audit passed, fresh kernel replay passed.
```
