# 定理 4 的阶段内核复验

2026 年 12 月 21 日（东京时间）完成。该快照包括定理 1、2、3、4 和 25。

本地快照为 `build/thm4-sources.tar`。从空目录展开全部源文件，复用锁定的外部依赖包和工具链，未复制本项目的编译产物。执行 `./check.sh --clean` 退出码为 0。下列 SHA256 对应本次复验，重新运行时日志可能因编译时间和警告顺序而变化。

| 文件 | SHA256 |
|---|---|
| `build/thm4-sources.tar` | `3be0afe2a1eda3b3eeb7bacd3c185b518b273a74a515f15e7e6fe459402871dd` |
| `CrossZero/TheoremFour.lean` | `504a55e68ed84668f3c1d8c8a07929dda43b717f7bc62cacd241732f2e22fcac` |
| `CrossZero.lean` | `817ca1adc3d1a259202bbb4c8541c1b256dc4c60764d00f85cd6f2033fe4e95f` |
| `Audit.lean` | `db2de626c7b093296c8de129331df76f768e5886db060b57a275eaac2e65e917` |
| `build/thm4-clean.log` | `5e29e642ced982e2004ed0c7b59ee7443229492739eb5533535c15ffc5964c46` |

当前源码的复验命令见 [README](../README.md)。以下摘录仅对应早期快照。

## 日志摘录

```text
Verified all 946 FourCycles sources, including 8 patched for Lean 4.36.
Build completed successfully (11266 jobs).
Verified 13303 declarations in 940 modules, axiom union [propext, Classical.choice, Quot.sound]
'CrossZero.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem25' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Distance.lower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Power.Upper.Triangle.three' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Distance.fixed_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Distance.compare_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.Distance.attain' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossZero.theorem4' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying CrossZero with --fresh
CrossZero compiled, axiom audit passed, fresh kernel replay passed.
```
