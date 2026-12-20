# 审定稿的量词和验收表

基准是 `cross-bzero-56p-final-20261219`，提交 `56edebd2dff54d8456b46de9258ca485b89e829a`。页码按 [56 页 PDF](../output/pdf/crossing.pdf) 给出。以下六条为全文所有 `thm` 环境。六条证明汇总为 [`CrossZero.main_theorems`](CrossZero/PaperWitness.lean#L63-L65)，其类型为 `Theorem1 ∧ Theorem2 ∧ Theorem3 ∧ Theorem4 ∧ Theorem21 ∧ Theorem25`。下文省略统一命名空间 `CrossZero`。复验方法见 [README](README.md)。

## 通用定义

* 场是实平面两分量次数至多二的多项式，范数为依次按 1,x,y,x²,xy,y² 展开的 12 系数欧氏范数。X(B) = (−y + Bx², x(1+y))。归一化场 Y(B,k,α,b,δ) = X(B) + (−kq²+(b+αq)x,δ)，q = 1+y。归一化前的 x² 系数约束始终指第一分量。
* 在单位闭上半球用大圆距离。ι(x,y) = (x,y,1)/√(1+x²+y²)。H 是 ι({q=0}) 的闭包并上赤道 Y≥0 半圆。F(d) 是 |x|≤1/√d 下 q=0 和 q=(1+2d)(1−dx²)/(2d) 两弧的像，d>0。Γ(B) 在 B<0 为 F(−B)，其余为 H。Uρ(S) = {u | dist(u,S)<ρ}。
* 周期轨为非平衡周期解的像，极限环为孤立的周期轨。N(Y,Uρ(S)) 对整条像落在管内的孤立周期轨求和，重数为任意横截面上该场真实首次返回位移的消失阶。可用有限子和的上确界，取值 ℕ∞。实现时要求互异、双曲、同一场，且每一整轨到指定集合的 Hausdorff 距离趋零。
* q₀(k)=2/(1+√(1+4k))，B⋆(k)=(1−q₀)/(2−q₀)，k∞(B,α)=B(1+B)α²/((1−B)(1+2B)²)。n 按下表从上到下取首个命中项。

|条件|n|
|---|---|
|α≠0、k<0、B>B⋆(k)|3|
|α≠0、B>0、0≤k<k∞(B,α)|3|
|α≠0、B≠B⋆(k)|2|
|α=0、k<0、B>B⋆(k)|2|
|其余|1|

## 正式目标，依证明优先级排列

1. **定理 1，p.2，intro.tex / main**。∃ρ,η>0，∀Y，‖Y−X(0)‖<η ⇒ N(Y,Uρ(H))≤3。∃Yⱼ→X(0)，第一分量 x² 系数恒为 0，每场有三个互异双曲环趋于整个 H。另有 ε>0，使每个 |B₀|<ε 的固定基点满足 inf_{η′,ρ′>0} sup_{‖Y−X(B₀)‖<η′} N(Y,Uρ′(Γ(B₀))) 在 B₀<0 为 2，其余为 3。每个这样的 B₀ 都有 Yⱼ→X(B₀)，第一分量 x² 系数恒为 B₀，每场有对应数量的互异双曲环趋于整个 Γ(B₀)。缩管与缩参数在固定基点层面可依赖 B₀。
2. **定理 2，p.3，intro.tex / projectionth**。∃ρ,η>0，∀‖(B,k,α,b,δ)‖<η，N(Y,Uρ(H))≤n(B,k,α)。∀(Bⱼ,kⱼ,αⱼ)→0，∃(bⱼ,δⱼ)→0，使充分大的每个 j 在同一场中有 nⱼ 个互异双曲环，所有这些环到 H 的最大 Hausdorff 距离趋零。固定基点的达界序列另需 §11.1 和 §11.2。
3. **定理 3，p.4，intro.tex / pathth**。∃一个 ρ>0、四元组序列 (k,α,b,δ)→0 且 k<0、Bₕ<0<B𝒻 均趋零。每个四元组在原坐标全程固定，只变 B。在 Bₕ 左邻域及该点恰有两个单环，在 Bₕ 上鞍点的真实同宿环生出第三个外环。在整个 (Bₕ,B𝒻) 同三个双曲环连续延拓，经过 0。在 B𝒻 外两环并成一个二重环，折叠非退化，内环仍为单环。右邻域恰余内环。全程所述各环趋于 H。同宿环不计入 N。
4. **定理 4，p.4，intro.tex / metric**。任意 D↓0、Y_D→X(0) 和该场三个互异且趋于 H 的环，令 e_D=‖Y_D−X(−D)‖，s_D 为三环到 F(D) 的最大 Hausdorff 距离。liminf e_D/D≥1/√2，liminf s_D/D≥1。若 e_D/D→r∈[1/√2,1]，则 liminf s_D/√D≥1−√((1+√(2r²−1))/2)。每个 r 存在双曲实现等号的族，在 r=1 还能实现 s_D∼D∼e_D。
5. **定理 21，p.39，uniquecusp.tex / onecusp**。∃固定小系数邻域、固定大高度下界，使每个充分小且 n=3 的 (B,k,α) 有唯一 (b,δ,Q) 在此范围内，满足正规转点、两侧真实通行开通和 f=D=∂zD=0。这里 f=F_L−F_R，D=d log((∂zF_L)/(∂zF_R))，z 随 Q 增，d>0 在求导时固定。解实解析依赖三参数，对应三重极限环并随三参数趋零而趋 H。仅变化 (b,δ) 可在其任意近处得到三个单环。
6. **定理 25，p.51，separation.tex / radius**。固定充分细的 Uρ(H)，对所有充分小 D,e>0，在闭球 ‖Y−X(−D)‖≤e 内以及另加 Y.p20=−D 的截面上，最大 N 分别在 e≤R_all(D)、e≤R_fix(D) 时为 2，严格超过时为 3。均可用互异双曲环达到。两问题中 N=3 场集在相应空间的闭包到 X(−D) 各有唯一最近点。写 z=(p,ℓ,v,r,t)，z₀=(0,−1,0,1,1)，Ψβ=v(pt²−ℓrt+vr²)−β(t+β)(ℓ²−4pv)。取 (z₀,0) 附近 z=z₀+λ∇Ψβ、Ψβ=0 的解析解。最近场为 (p+ℓy−βx²+vy²,x(r+ty))，z=z(β)，截面取 β=D，全空间取 β=β_D，由近零根 D=β_D+½(R_fix²)′(β_D) 给定。R_fix(β)=‖z(β)−z₀‖，R_all(D)=√((D−β_D)²+R_fix(β_D)²)。还须证 R_fix(D)=D−3D³/2+O(D⁴)，R_all(D)=D/√2·(1−3D²/16+O(D³))。

## 核验进度

下列复验链接记录不同阶段的源码快照。最终全库的本地独立复验中途停止。当前源码的复验命令见 [README](README.md)。

|目标|已编译的依据|完整声明|
|---|---|---|
|1 统一上界及三环实现|[TheoremOne.lean](CrossZero/TheoremOne.lean) 的 `theorem1` 和 `theorem1_sequence`。任意十二参数二次场的 `uniform_upper` 在原球面管内计重数，`zero_sharp_sequence` 保持第一分量 x² 系数为零|完整声明已证|
|1 负、零、正固定基点|`fixed_bases`、`fixed_negative`、`cyclicity_zero`、`fixed_positive`、`theorem1_sequence`。每个充分近零的固定 B 有相应的 2、3、3 计重数等式与双曲实现序列，保持 x² 系数 B|完整声明已证|
|2 五行统一上界|[ProjectionCount.lean](CrossZero/ProjectionCount.lean) 的 `projection_upper` 与 `UpperArc.Projection.high`。包括零倾斜、B=B⋆ 和 k=k∞ 等号边界。使用同一球面管并计真实首返重数|上界已证|
|2 全部五行的同场达界|[TheoremTwo.lean](CrossZero/TheoremTwo.lean) 的 `Mixed.triple_shots`、`Mixed.projection_sharp` 和 `theorem2`。允许三参数沿任意序列趋零，包含跨行及任意快地贴近分界。每个足够大的序号使用一个场，全部双曲环到 H 的距离同时趋零。见[阶段复验](reports/theorem2.md)|完整声明已证|
|3 同宿出生、穿零追踪、非退化折叠|[TheoremThree.lean](CrossZero/TheoremThree.lean) 的 `theorem3`。同一原坐标扰动在整个 B 区间固定。`Scenario` 给出上鞍点的全时间真实同宿解、最外环从右侧趋向整条鞍环、同三环穿零、外两环并合以及管内穷尽性。计重数为 2、3、3、1。见[阶段复验](reports/theorem3.md)|完整声明已证|
|4 距离界与实现|[TheoremFour.lean](CrossZero/TheoremFour.lean) 的 `theorem4`。三项下界均在原坐标中成立，`Distance.attain` 对每一比值给出真实三双曲环达界族，含 r=1 时同时实现两个线性等价，见[阶段复验](reports/theorem4.md)|完整声明已证|
|21 唯一三重环及解析延拓|[TheoremTwentyOne.lean](CrossZero/TheoremTwentyOne.lean) 的 `theorem21`。在固定小系数邻域和固定大高度截断内，每个足够小的三环切片恰有一个三重解。联合实解析，整环趋于 H，仅变 b、δ 可在任意近处得到三个互异双曲环。秩、闭包边界排除、参考路径计数三项均已证|完整声明已证|
|25 半径、最近点与展开|[TheoremTwentyFive.lean](CrossZero/TheoremTwentyFive.lean) 的 `theorem25`。两种闭球的精确计重数阈值、等号情形、双曲实现、各自闭包的唯一最近点和两条渐近展开|完整声明已证。[阶段构建及内核复验](reports/theorem25.md) 通过|

## 直接核对原场、轨道和重数

* [Model.lean](CrossZero/Model.lean) 的 `Y_eval`、`Y_sub_base`、`H_eq`、`chain`、`cyclicity` 对应论文的坐标、原系数、图形和局部环数。[Reuse/PoincareDisc.lean](CrossZero/Reuse/PoincareDisc.lean) 的 `InTube` 只要求整条周期轨的球面像包含在开管内。与目标图形的双向 Hausdorff 距离用于追踪和实现。
* [Reuse/Defs.lean](CrossZero/Reuse/Defs.lean) 的 `IsPeriodicOrbit` 要求全时间的非恒定周期解。`IsFirstReturnMap` 包含同一场的微分方程、最小周期、横截性、正返回时间以及到达前不碰局部截面的条件。[OrbitWitness.lean](CrossZero/OrbitWitness.lean) 的 `returnOrder` 对轨道上任一点、任一横截直线给出实际返回和消失阶的一致性。[ReturnCount.lean](CrossZero/ReturnCount.lean) 的 `N_by_returns` 把 N 等同于对真实首返位移阶数求有限子和的上确界。
* [RealizingOrbits.lean](CrossZero/RealizingOrbits.lean) 的 `theorem1_orbits`、`theorem2_orbits` 直接选出整列轨道，每项一次选定，`maxDistance` 取该项所有环的最大距离。`CompleteList` 同时证明计数等式、互异、双曲、真实首返一阶和所在管内的穷尽性。定理 2 允许列表长度随序号变化。
* [LoopPair.lean](CrossZero/LoopPair.lean) 的 `Transition.Half.close` 和 [LoopBirth.lean](CrossZero/LoopBirth.lean) 的 `Transition.Setup.Route.birth_orbit` 在同一底截面拼接两条真实半轨。[LoopOrbit.lean](CrossZero/LoopOrbit.lean) 的 `Homoclinic` 要求全时间单射解、两端趋向同一上鞍点及整环像等式。[LoopDiagram.lean](CrossZero/LoopDiagram.lean) 的 `Scenario` 同时包含外环到含鞍点整环的双向收敛、折叠和 [PathDiagram.lean](CrossZero/PathDiagram.lean) 的全部周期轨分类。[PathUnfold.lean](CrossZero/PathUnfold.lean) 的 `Nondegenerate` 检查真实首返位移在固定底截面上的二阶导数非零和对原参数 B 的偏导数严格负。
* [PathPhysical.lean](CrossZero/PathPhysical.lean) 的 `theorem3_path` 与 [PathFamily.lean](CrossZero/PathFamily.lean) 的 `theorem3_orbits` 给出固定的 ρ、a、C>0，0<a≤1/16。可一次选定 δ(h)、出生点、折叠点和误差 ξ(h)→0。对每个充分小的 h>0，在 |B|≤a h² 上保持 k=−h²、α=h、b=−11h/10、0<δ(h)<Ch²。[PathArrangement.lean](CrossZero/PathArrangement.lean) 的 `Arrangement` 用原平面补集的有界连通分支表达环的内外嵌套，含出生和折叠两点。`Transition.Diagram.returns` 给出三支各自一阶和合并环二阶。
* [CuspPassages.lean](CrossZero/CuspPassages.lean) 的 `theorem21_passages` 以两侧实际首次到达底截面表述方程，在同一截断内量化所有局部导数为正的坐标 Q=χ(z) 和常数 d>0。闭轨时的横截性由 `Params.high_open` 推出。[CuspPhysical.lean](CrossZero/CuspPhysical.lean) 的 `theorem21_orbits` 反向捕获任意重数至少三的高极限环，唯一性包括参数对和整个轨道像。[CuspCycle.lean](CrossZero/CuspCycle.lean) 的 `Nearby` 只变 b、δ，并要求三条新轨道同时接近原三重环。
* [PaperWitness.lean](CrossZero/PaperWitness.lean) 的 `theorem4_orbits` 证明定理 4 中任意给定的三环族最终在固定管内双曲且穷尽。`theorem25_orbits` 对两个闭球分别给出达到最大值的完整轨道列表。`Cusp.Cycle.returns` 和 `Transition.Nondegenerate.returns` 将三重、二重结论逐条还原为真实首返的阶数。

## 证明节点

以下按证明进展记录中间结果。各处的待证情形、声明数量和审计范围以该阶段为准。

以下按证明推进顺序记录。个别早期记录叙述当时尚待解决的事项。上表列出各条最终声明，后续记录给出闭合步骤。

* `Model.lean` 给出 `Y_eval`、`Y_p20`、`Y_sub_base`、`Y_dist_sq`、`H_eq` 和 `chain_compact`。其中 `Y_sub_base` 证明 B 变化时原坐标中的扰动向量不变。N 在完整球面管内以有限子和的上确界计数。
* `Turns.lean` 的 `q_sign` 用积分因子和周期性排除 q=0。`regular_abs_turn` 在最大 |q| 处给出严格负的水平速度。`max_height_injective` 用 ODE 唯一性保证同一场两个同高周期轨像相同。
* `Balance.lean` 从实际轨道推出 (2.11)，对 q 的两种符号同时建立加权能量导数 `deriv_energy`。周期性迫使阻尼在轨道某处为零，见 `damping_zero`。以此代替引理 5 开头的散度论证。
* `Strip.lean` 的 `high_abs_turn` 排除 |q|≤1/4 内的周期轨。`Capture.lean` 的 `capture` 证明对任意 M≥0，各参数绝对值≤1/16 时，整条轨道落在半径 min(1/32,1/(3+M)) 的 H 管内就有 q>0 和 Q>M。`capture_return` 给出经过该点的竖直线上的真实局部首返及其重数。
* `TwoArcs.lean` 用等高弦的最大时间差与介值定理排除反序速度。`OrbitArcs.lean` 的 `two_arcs` 将此应用到 (1.2) 的极小周期参数化。若整轨在 q>0，且从最高点起算，则每个极小周期内恰有一次严格下降和一次严格上升，两弧内部速度分别严格负、正。该结论不需要小参数。
* `Height.lean` 给出以高度倒数为变量的四次式的单调性以及最低点 q<4。`Escape.lean` 沿真实轨道微分 W=v²/2+q/2+2/q。在固定 W 的紧子水平集上，参数趋零时 W′/v 延拓到 1−q/2−2/q≤−1。`Params.escape` 因此证明任给 R≥1，充分小的参数下，只要轨道有一点 q>16R²，就有最低点 q<1/R，并且在 [1/R,R] 中下降弧 x<−R、上升弧 x>R。
* `ArcSections.lean` 的 `UpperStart.times` 给出任一中间高度的两次命中以及相应的上下弧时间区间。`Bottom.lean` 的 `Params.bottom_span` 证明低弧覆盖任意预定的有界横坐标区间。`Params.bottom_unique` 证明参数充分小、Q>64 的周期轨恰有一个点在 x=0 且 q<1/2，并且不经过端点 (0,−1/2)。这里与极小周期参数化的单射性合用即得每周期唯一通过。
* `Sweep.lean` 证明上弧命中每个上半平面方向，含两个水平端点。`DiscBounds.lean` 和 `Hausdorff.lean` 在大圆距离下完成引理 5 的双侧收敛。`Params.high_hausdorff` 给出 R≥2、参数充分小、Q>16R² 时 d_H(Γ,H)≤4π/R。`Params.tendsto_high` 给出任意滤子下的收敛，`Params.high_in_tube` 使高度截断能用于原管内下界。
* `Interior.lean` 用水平弦的紧填充与横截处的开映射性质证明轨道补集中的有界连通分支。`Enclosure.lean` 选出原场中心附近局部唯一的平衡点、证明收敛，并证整块 |x|≤2、1/2≤q≤2 的矩形均被包围。`Geometry.lean` 的 **`CrossZero.lemma5`** 为审定稿引理 5 完整声明。输入是场趋于 X(0) 和最终为周期轨。第一部分对任意缩管序列推出 q>0 且最高值趋于无穷，第二部分仅假定最高值趋于无穷，即得整轨到 H 的双侧 Hausdorff 收敛、包围近原点平衡点，以及任意极小周期参数化上最高点与底截面各一次。
* `FirstHit.lean` 在实际 ODE 解上证明首个正时间命中的唯一性和正反段拼接。`Arrival.lean` 定义 (2.12) 的两侧首次到达高度与差，域外占位值不用于判断闭合。`Shooting.lean` 的 `Params.root_iff` 证明参数充分小时，对每个 Q>64，正规转点、两侧实际到达且 f=0 等价于恰有一个最高值为 Q 的周期轨像。`Params.high_root` 还证明这两段时间之和为极小周期。周期轨像与孤立极限环须区分。
* `Event.lean` 和 `SmoothHit.lean` 通过隐函数定理与整个变长时间段上的紧性证明真实首次到达的持续性和联合光滑性。`Transport.lean`、`FlightDet.lean` 在开轨段上证明包括可变终止时间的 Liouville 公式。`SmoothShot.lean` 与 `Slope.lean` 把它用于每条真实通行。`Params.high_open` 从高处闭合推出两侧的开通条件。`Params.transShot.variation` 给出原轨道上的散度积分与到达斜率恒等式，`Params.openTurn.slopes` 给出两个严格负号，`Params.openTurn.f_deriv` 和 `critical_iff` 给出 (2.13) 和临界点与 D 零点的等价性。
* `BottomReturn.lean` 和 `ReturnIdentity.lean` 在直线底截面证明真实首次返回 P 满足 P(FR(u)−h)=FL(u)−h，其中 h=FL(Q)=FR(Q)。两次经过的计时也与真实首返时间相等。`Order.lean`、`Isolation.lean` 分别处理平滑变元替换的消失阶（包括无穷阶）与孤立性。`Multiplicity.lean` 的 **`Params.high_multiplicity`** 从参数充分小、周期轨和 Q>64 推出孤立极限环与孤立零点等价、重数等于 f 在 Q 的阶、Floquet 乘子等于 exp(D/d) 和双曲性等价于 D≠0。此处直接换到底截面，用于保证同一场首返和计重数。上转点曲截面上首返的另一种表达仍可另证。
* `HighCount.lean` 证明同一截断高度以上，以极限环为指标和以孤立转点为指标的重数总和相同，并给出两种缩管比较。`Projection.lean` 的 **`Params.theorem2_iff`** 是定理 2 与式 (9.1a) 加同一场双曲高零点实现的双向等价。它不含对通行域或分析估计的额外假设。`HighBound` 和 `HighSharp` 均仍需证明。
* `OrderBounds.lean`、`TestOrder.lean` 给出 D 与 f′ 在每个正则开通点的消失阶相同，非零值时为零。`Params.high_order_test` 给出每个高周期轨重数等于 D 的阶加一。`CountedRolle.lean` 的 `Params.shooting_rolle` 在同一开通区间上处理任意有限集的计重数 Rolle 步骤。开通性见下面的 common_passage。
* `OneSided.lean` 用二次场在特征方向直线上的法向分量恒号，排除周期轨水平弦填充区域内有非水平实特征方向的平衡点。`LowRegion.lean` 排除填充内部 0<q≤1/2 的平衡点。`Annulus.lean` 的 `Params.annulus_turns` 证明两高闭轨之间任何 q 速度为零的点均在 q<1/2 向右或 q>4 向左。此路线旨在直接处理闭合点之间的通行，不预设慢流投影。
* `Continue.lean` 从局部 Picard 存在性及紧集内的统一短时延拓推出完整前向解。`Trapping.lean` 用 ODE 唯一性和水平弦填充的边界性质证明中间转点正反两向均受限于两轨间的紧集。`Oscillation.lean`、`Excursion.lean`、`SignedMotion.lean` 利用辅助函数 (1−q)q′ 在每个停点处严格增加，排除 q′ 最终单号，迫使有一段低于 1/2 的轨迹。`CommonPassage.lean` 的 **`Params.common_passage`** 证明充分小参数、同一场任意 256<a≤b、a,b 均闭合时，整个 [a,b] 的每一高度都正规且两侧真实通行开通。此处不要求限制漂移或假设到达域的形状。结论满足计数所需，未包括论文引理中最外端不闭合的情形及解析性。
* `ClosingCount.lean` 的 **`Params.high_counted_rolle`** 直接从任意非空有限组 Q>256 的真实闭合转点得出同一场、端点也计入的 D 零点重数不等式。`critical_witness` 证明若管内 N>m，则一对孤立闭合转点之间存在 D 零点有限集，其总重数至少 m。这一结论包括单个多重根。
* `LocalPrimitive.lean`、`InverseFactor.lean` 的 `openTurn.factor_identity` 从一次真实闭合及转点处逆积分因子为正，推出左右到达高度的芽相等。`Separable.lean` 在原场验证第二中心族的多项式逆积分因子 q[(1+vq)²+bx(1+vq)+Bx²]，其中 v=kq₀。`Centers.lean` 用反射处理可逆族。`Params.center_count` 给出小参数、δ=0、|b+αq₀|+|α||B−Bstar|=0 时原管内 N=0。若 b=α=0，闭合蕴含 δ=0。当 α≠0 时也已排除非零漂移，见下方 `Phase.lean`。
* `NestCount.lean` 核对系数、轨道像与孤立性后，将单巢上界用于已证的同一平衡点包围性。`Params.high_geometric` 和 `Params.tube_geometric` 分别证明 Q>64 与原 H 管中的不同极限环至多三条。
* `Normalization.lean` 的 `charts` 对每个 B₀<1 给出附近十二参数场的正规化选择、正规形参数收敛、正时标与球面仿射作用的一致收敛。`Transfer.lean` 的 **`uniform_geometric`** 证得存在统一的球面管径和十二系数邻域，管内不同极限环至多三条。`uniform_hyperbolic_upper` 在管内全双曲时给出 N≤3。`normalized_upper_iff` 对原始计重数上界与正规形上界给出无损等价，`ProjectionUpper.uniform` 说明定理 2 上界蕴含定理 1 统一上界。该蕴含式的前提尚未闭合。
* `ChainHeight.lean`、`ChainLimit.lean` 给出 R≥2 且 0<d≤1/(8R²) 时 d_H(F(d),H)≤4π/R，含水平端点。`FixedUpper.lean` 证明不同极限环至多三条的结论也适用于各固定基点，并从定理 2 的计重数上界推出各基点的 2/3/3 计重数上界。`FixedSharp.lean` 的 `sharpAt_iff_sequence`、`SharpAt.le_cyclicity` 核对序列与下界，`ProjectionSharp.zero_sharp` 从定理 2 的下界选出 B 恒等于零的三环实现，`ProjectionUpper.theorem1_iff` 给出定理 2 上界假设下定理 1 与固定基点达界的等价。这些归约没有证明达界。
* `Potential.lean`、`ReferenceLevel.lean` 和 `ReferenceReturn.lean` 在 B=0, k=−(S−1)/S², α=b=δ=0 证明 `Melnikov.ref_periodic`。对每个 64≤Q<S 存在唯一最高点为 Q 的真实周期轨，两半首次到达底截面且横截。轨道受能量 x²/2+q−(S−1)q²/(2S²)−log q 控制，q>exp(−S−1)。此族未扰动时均非孤立。`MovingSegment.lean` 和 `FirstVariation.lean` 的 `Segment.flat_change` 在实际变场、变时刻和变端点的整段解上证明一阶余项消去。
* `HalfWidth.lean`、`Abelian.lean` 核对单侧弧的符号和有限积分区间。`CorrectedEnergy.lean` 与 `VariationIdentity.lean` 沿扰动 (0,−c,aα,ab,aδ) 直接微分修正能量，c=(S−1)/S²。`MelnikovSlope.lean` 的 **`Melnikov.split_variation`** 给出真实 f 在 a=0 的导数等于负公共因子乘 ∫(b+αq−δ/q)√(2(V(Q)−V(q))) dq/q，其中 V(q)=q−cq²/2−log q，积分从 exp(−S−1) 到 S，根号内非正时取零。`b_transverse` 得到对 b 的导数严格负。这里未假定变分展开或零点存在。
* `ImplicitRoots.lean` 至 `SignRealization.lean` 在有限个有序变号区间上，用对共同 b 的横截性、隐函数和中值定理，同时选出同一场的简单根。无需假设各区间原有的零点已简单。这里的 b 是线性漂移，B 仍精确固定。
* `MomentAlgebra.lean` 至 `FourSigns.lean` 以原变量积分证明四个有序高度变号。利用全微分把 α=1、b=−1−cK、δ=cD 的矩化为 c 倍的权 q²−K−D/q 积分 J。固定 M≥64，K=M²+1，选 L>max(M,2048(K+1))，用鞍端逆矩下界择 D 使 J(S)=0。鞍端宽度差积分的对数项给出 L<Q<S 处 J(Q)<0。稍减 D 后 J(S)>0，故有 Q<R<S 处 J(R)>0。与 J(M)<0、J(L)>0 合用得到 `Melnikov.four_signs`。未用浮点判号。
* **`ZeroSharp.lean` 独立证明定理 1 的零基点达界**。`Params.zero_shots` 在任意给定的零参数邻域、任意 M≥64 中给出同一 B=0、k<0 场的三个不同高度 Q>M 的简单闭合点。`zero_sharp`、`zero_sharp_sequence` 给出十二系数范数下 Xⱼ→X(0)、Xⱼ.p20=0、每场三个互异双曲极限环同时在球面 Hausdorff 距离下趋于 H。`three_le_cyclicity_zero` 证明 3≤cyclicity(0)。这三条声明没有投影定理或其他分析假设。
* `Saturation.lean` 用原管内不同极限环的基数上界和三双曲环穷尽该管，给出 `zero_saturated_sequence`。存在固定 ρ>0，序列充分靠后的每一场 N=3 且管内所有极限环均双曲。
* `FlightContinuity.lean`、`RootContinuity.lean` 以实际首次到达时长归一化轨道时间。`Params.root.cover` 给出全轨等于两弧的并，`Params.root.close_images` 对任意近场、近闭合点给出原球面上全轨的双向 Hausdorff 逼近。
* `SimpleBranch.lean`、`ThreeBranches.lean` 和 `Crossing.lean` 的 **`crossing_sequence`** 给出固定管径 ρ、四元组 aⱼ=(kⱼ,αⱼ,bⱼ,δⱼ)→0、kⱼ<0 及 rⱼ>0 趋零。在整个 |B|≤rⱼ 上原场差严格不变，预先编号的三条不同双曲极限环穷尽管内所有极限环，N=3。最高点高度为 B 的 C¹ 函数，整轨随 B 在球面 Hausdorff 距离下连续，对 B 和编号一致趋于 H。这里只取穿零的闭子区间，没有断言其端点发生同宿出生或折叠。`Params.ListsCycles` 是上述穷尽与 N=3 的明确合取，均已证明。
* `PowerEnergy.lean` 至 `PowerOval.lean` 建立两侧非零固定基点的统一幂函数第一积分。在 d=−2B≠0、c=−k 时，W=q^d，V=W(−1/d+q/(1+d)−cq²/(2+d))，E=Wx²/2+V。`Power.Band` 只列实数不等式，逐项为势能端点隔离、区间两端的力符号及中间宽度。`Power.ref_oval` 证明实际周期轨恰等于条带内完整能量水平集。`Power.split_variation` 从变场、变时刻的两段真实轨道推出首阶矩的权 W(b+αq−(1−d)δ/q)/q。`Power.realize_signs` 在任意有限组紧区间上由矩变号与参考轨距离界得到真实同场、固定 B 和 k 的双曲实现。两侧区间、不等式和球面距离界见下。
* `LevelLimit.lean` 的 `Levels.converge` 给出非正能量水平集双向逼近紧零能级的准则。`NegativeData.lean` 至 `NegativeLimit.lean` 在 d=−2B∈(0,1/32]、k=0 时核验这条准则，零能级在原球面上恰为 F(d/2)，并证明负能量水平集的逼近包括两个端点。
* `PowerMoments.lean`、`PowerEstimate.lean` 与 `NegativePrimitive.lean` 至 `NegativeSigns.lean` 处理负基点的达界。用 q^d 乘水平半宽三次方的原函数，证明 (2d+3)/(1+d) 倍一阶矩减两倍质量等于 d(−V(Q)) 乘半宽对 dq/q 的积分。该正数在 Q↑(1+d)/d 时趋零，质量保持正下界及有限上界，逆矩趋于无穷。于是在任意近的三个通常高度上得到 +、−、+，可在选好测试点后统一选足够小的正积分下端。
* **`NegativeSharp.lean` 无条件证明定理 1 的固定负基点两环达界**。`Power.Negative.realize_pair` 在任意参数邻域中保持第一分量 x² 系数 B 和 k=0，给出同时靠近 F(−B) 的同场两条互异双曲极限环。`negative_sharp_sequence` 和 `two_le_cyclicity_negative` 对每个 −1/64≤B<0 证明原坐标序列和 2≤cyclicity(B)。上界的范围见下文 `fixed_negative`。
* `PositiveData.lean` 至 `PositiveSigns.lean` 取 t=2B、d=−t、c=(S−1)/S²。在 (128/t)²≤Q<S 得到参考轨。通过质量上界、一阶矩下界和鞍点能级的逆矩下界校准 δ，再加入积分为零的全导数项，控制鞍点处的单侧对数项，得到严格的四点交替符号。所有不等式均在实数上直接核验。
* `SphericalCriterion.lean`、`PositiveRectangle.lean`、`PositiveLimit.lean` 从矩形内能量的统一上界、下转点和射线交点，证明 Q 趋于无穷时对所有 S>Q 的球面 Hausdorff 收敛。`positive_sharp_sequence` 给出固定正基点在 (0,1/64] 的同场三条互异双曲极限环达界。
* **`PositiveSharp.lean` 中的 `fixed_sharp_sequence` 和 `fixed_lower`** 无条件证明上述闭区间内的各固定基点达界与相应计重数下界。由此 `ProjectionUpper.theorem1` 把整个定理 1 归约到定理 2 的上界部分，后者仍待证明。
* `FixedReduction.lean` 的 **`theorem1_iff`** 证明定理 1 当且仅当十二系数统一上界和充分靠近零的固定负基点二重上界。`cyclicity_zero_le_iff` 由有限整数的离散性给出统一上界和零基点 cyclicity≤3 的等价。`fixed_saturated_sequence` 为非负小基点提供统一半径，使实现序列最终在该管内 N=3 且全双曲。
* `DulacDisk.lean` 引用 FourCycles 的 `disk_return`、`sink_sign`、`ascending_zero` 与 `ReturnAt.multiplier`。若吸引焦点被周期轨包围，则有一条包围它的周期轨的首返乘子至少为 1。`DulacCertificate.lean` 从沿轨严格微分不等式反证存在这样的轨道。只需辅助多项式在每条包围轨道上至少一点为正。
* `CentralStrip.lean`、`LVResidual.lean`、`LVBarrier.lean`、`LVSign.lean` 和 `LVPositive.lean` 直接处理相位缺陷为零的非可逆情形。令 v=kq₀、s=max(−4v,0)，取辅助多项式 m=q[(1+vq)²+bx(1+vq)+Bx²]+δ[b((1+2v)q+1/(1+2B))−sx]。计算 Y·∇m−div(Y)m=δR。当 δ≠0，证明包围中心的每条轨道上处处 R>0。证明用到 q 的上转点、负 v 时的仿射直线限制，以及下方竖线处由 16q+|δ|x² 的最小值得到的 |δ|≤32q。
* **`Phase.lean` 中的 `Params.phase_drift` 和 `Params.phase_count`** 无条件闭合零相位缺陷分支。小参数下，相位缺陷为零且有真实包围周期轨蕴含 δ=0。对所有这样的参数，高于 64 的孤立重数总和及固定细管内 N 均为零。`Params.phase_positive` 给出其余孤立高闭合点的严格正相位缺陷。
* `LVIntegrals.lean`、`LVClosure.lean` 建立第二中心族的分离变量积分。在 Q≥4、δ=0、两侧通行开通时，`Params.LV.closed` 直接给出 f=0。证明逐条核验两原函数在整段轨道上有定义。
* `BaseOval.lean`、`BaseOpen.lean` 从 q−log q 两端的强制性证明每个有限 Q≥64 在零场两侧真实通行且闭合。`BaseMoments.lean` 在任意指定的高起点取得三个与 S 无关的测试高度，给出 S 充分大时的严格交替符号和固定正裕量，并证明零参数处所有这些有限高度的 ∂ᵦf<0。
* `MixedFactor.lean`、`MixedChart.lean`、`MixedLimit.lean` 用 λ=B(1+2kq₀)/q₀−k，b=−αq₀+αλ(q₀²−K)，δ=αλD。利用两个精确中心恒等式，连续两次应用中值定理分离因子 αλ。沿 B=0、k=−c(S) 的对角线计算原点混合导数，得到对任意相对趋零速度成立的两次变号。
* **`Mixed.two_shots`** 对每个 M≥64、任意小的五参数邻域和所有充分小的指定 (B,k,α)，当 α≠0、B≠B⋆(k) 时，只改变 b、δ 即在同一场实现两个高于 M 的简单闭合点，且 αλδ>0。

### 定理 2 的第 3 行与第 5 行达界

* `BaseLinear.lean` 从零场处真实首返的一阶变分得到两个有限高度上的异号，`Mixed.one_shot` 给出任意指定小三元组的一条简单闭合轨，可取 b、δ 均为正。
* `Mixed.guaranteed_sequence` 对任意 (Bⱼ,kⱼ,αⱼ)→0 同时选择 bⱼ、δⱼ→0。在每项 αⱼ≠0 且 Bⱼ≠B⋆(kⱼ) 时得到两个双曲环，在其余项得到一个。每项只选一个场，所有距离精度用同一列场。证明在给定三元组序列上作对角选取，未对任一分量的趋零速度附加限制。
* `Mixed.sharp_sequence` 在充分大指标任意交替命中第 3 或第 5 行时给出定理 2 的完整达界结论。第 4 行的进一步结果见下文。

### 定理 2 的第 4 行及任意投影序列

* `PowerEnergy.lean` 在 d=−2B 为零时取对数势，在两侧取幂势，导数公式统一，不要求原函数值关于 d 连续。两种固定非零基点的达界证明已按新定义重验。
* `Power.Upper.saddle_exists` 取 U=1/(−kq₀(k))，由 B>B⋆(k) 得 d(U−2)<2。当 d>0 时这正好给出 V(U)<0。分别处理 d<0、d=0、d>0 的下端极限后，在给定 M≥1024、参数充分小时得到适用于整个 [M,U) 的参考场能级带。下截点可依赖 (B,k)。
* `Power.Upper.moment_drop` 对上鞍点处为正的连续权函数，加入全微分去掉最低转点的不利贡献，用对数积分证明任意靠近 U 的某个正则能级上加权积分比鞍点值小。`Power.Upper.three_signs` 在 α=0 时从固定高度的两处符号得到三处严格交替符号。`Power.Upper.two_shots` 只调 b、δ 就能实现两个高简单根，并保持指定的 B、k 和 α=0。
* **`Mixed.pair_sequence`** 对任意趋零三元组序列同时实现 min(2,nⱼ) 条双曲环，最大球面 Hausdorff 距离趋于零。`Mixed.sharp_below_three` 对最终只遇到第 3、4、5 行的任意混合序列给出全部 nⱼ 条。`Mixed.projectionSharp_iff_three` 证明余下达界等价于只在 n=3 时的逐邻域实现，`Mixed.theorem2_iff_three` 同时保留计重数上界要求。

### 上鞍点处的统一矩估计

* 设 d=−2B，U 为上鞍点高度，a(r)=1−r/U，Z=2(V(U)−V(r))/W(r)，D=2/(U−2)−d。这里 D=2(B−B⋆(k))。`Power.Upper.profile_mono` 证明 D>0 时 Z/a² 在 (0,U) 上单调不减，且不超过 U−2。证明直接微分 W(Z−(U−2)a²)，不展开关于两个相近参数的差。
* `SaddlePrimitive.lean` 控制 W Z √Z/a 在两端的连续性和内部导数，√Z 在 Z<0 取零。`SaddleCutoff.lean`、`SaddleMargin.lean` 加入 (1+100r^η)⁻¹ 加权的三次原函数，给出逐点微分不等式。`SaddleIntegral.lean` 积分后给出 `first_strict`，即上鞍点能级的一阶矩严格大于 (q₀+D L/64) 倍的零阶矩，L 可预先任意指定为正数。
* `SaddleCompact.lean` 在给定紧区间上取得所需宽度，`Power.Upper.saddle_positive` 证明每个固定 K 在充分小的指定 B、k 且 k<0、B>B⋆(k) 时，方向 α=1、b=−q₀+λ(q₀²−K)、δ=0 的上鞍点积分为正。λ= B(1+2kq₀)/q₀−k。此项是可逆参考场的一阶矩估计。

### 定理 2 第 1 行的迭代邻域及定理 25 的一个闭包子集

* `TripleTests.lean`、`TripleMatch.lean`、`TripleRealize.lean` 把同一方向的四处严格符号放在同一个有限鞍点之前的三个正则区间，正、负 α 都保留三个区间。
* **`Power.Upper.sharp_on_fibres`** 对每个 ε>0，所有充分小的指定 B、k，若 k<0 且 B>B⋆(k)，则存在 D>0，使每个 η>0 下对一切充分小的非零 α，都可以固定 δ=αD，找到 |b|,|δ|<η 的同场三双曲环，三条轨道到 H 的 Hausdorff 距离都小于 ε。这里 α 的范围可依赖 B、k、η。该量词仍弱于第 1 行的任意三元组序列。
* **`Power.Upper.closure_three`** 对每个充分细且固定的球面管，以上 (B,k) 可逆场 Y(B,k,0,0,0) 落在保持 B、k 且管内总重数为三、所有环双曲的场集的闭包中。尚未给出完整闭包的另一包含方向、最近场或半径公式。


### 负基点的局部不变曲线

* `Saddle.average_derivative` 用实幂权重算子的换元和左端点方向的导数唯一性处理奇异微分方程。
* `Saddle.profile` 在实 Banach 空间 C([0,1]) 上使用隐函数定理。证明了解在区间缩放下相容，从而给出任意给定有限阶、随参数光滑的解 m，满足 (a+1)m + w∂wm = f(p,w,m)，其中 a≥0，基准点上 f 及其最后一个偏导为零。
* `Saddle.invariant_slope` 给出沿 z=wm 的方程 w′=wU、z′=wV 的局部不变图。假设 V/U 在基点的斜率方向导数非正。这里只得到局部图，尚需核对具体场及其真实通行。
* `Saddle.point`、`Saddle.moving_graph` 与 `Saddle.curves` 把上述方法用于左鞍点。对 0<d≤1/32，在 B=−d/2 的基准场附近，已证实际五参数场的移动平衡点和两条 C¹² 不变图。稳定图写成 x=f(p,q)，在基准点斜率为 1/((1+d)√(2/d))。不稳定图写成 q=g(p,x)，当 δ=0 时局部恒为零。这里的稳定和不稳定指图的切方向。穿越局部区域的定量公式尚待证明。
* `Saddle.chart` 证明 (x,q) ↦ (u,w) = (x−f(p,q),q−g(p,x)) 在移动鞍点附近有双侧 C¹² 局部逆。`Saddle.Curves.velocities` 在原向量场上证明精确分解 u′=Lu、w′=−Mw，L,M>0。`Saddle.Chart.expo_on_line` 给出 δ=0 时的特征值比 −xₛ/(b+2Bxₛ)，在基准点为 1/d≥32。
* `Saddle.high_power` 证明当 a>n 时，max(r,0)ᵃ 在 (r,a) 上联合 Cⁿ，包括 r=0。证明跟踪了幂乘任意有限对数幂的导数。`Saddle.homogeneous_smooth` 证明对紧支撑 Cⁿ 函数 F 及 k>2n，rᵏF(p,t/r) 在 r=0 也有 Cⁿ 延拓。`Saddle.smooth_division` 证明含参数的光滑除法。`Saddle.profile_ode` 对归一化后的单位区间问题给出真实微分方程在两端点也成立的解和解对参数的 Cⁿ 依赖，假设基准参数下右端恒为零。
* `Saddle.transit` 和 `Saddle.Transit.passage` 证明 0<d≤1/32 时左鞍点局部通行的存在性和精确幂率。可取任意充分小的正 W、U 固定两截面，入口为 u=t、w=W exp(−H(p,t))，出口为 u=U、w=tⁿ⁽ᵖ⁾C(p,t)，n 是该场该鞍点的比值，C 在 (基准参数,0) 处为正且 C⁴。对邻域中每个 t>0 给出整段位于 x<0 的原场解。`Saddle.Transit.path_good` 验证有效域覆盖全部中间点，`Saddle.Chart.pullback` 及 `Saddle.reclock` 还原原坐标、原时间。两截面之间的这段轨道尚未与上转点、底截面两段正则轨道拼接。
* `Saddle.upper_arc` 和 `Saddle.lower_arc` 核验了两条基准轨道段。`Saddle.up` 从入口沿原场逆向到上转点，整段排除底截面。`Saddle.Up.transverse` 和 `Saddle.Up.alpha_neg` 证明高度对入口坐标、对 α 的两个一阶导数均严格负。`Saddle.gap` 给出 t=(E(p)−Q)A(p,Q)，其中 A 在基点为正。`Saddle.Curves.wall_cross` 在低处沿整个水平轴使用稳定曲线的不变性，`Saddle.Gap.domain` 推出在此邻域内若确有高度 Q 的周期轨，则 E(p)>Q。
* `Saddle.L_pos` 和 `Saddle.Exit.floor_pos` 对出口附近的真实底截面首达映射核验了横向正导数。`Saddle.Exit.drift_pos` 证明不稳定分离轨的首达高度对 δ 的导数严格为正。`Saddle.Exit.arrival` 将三段轨道拼接，排除更早命中。
* `Saddle.law` 无条件给出每个 0<d≤1/32 的局部公式。对 (p,Q) 在 (基准点,(1+d)/d) 附近且 Q<E(p) 的情形，实际 FL(Q)=B(p)+(E(p)−Q)ⁿ⁽ᵖ⁾C(p,Q)。这里的 B(p) 记底端分离轨高度，区别于参数 B。C 为延拓至边界的正 C⁴ 因子，B 和 E 为 C¹⁰，n 为已核验的鞍比，所有闭轨满足所需单侧条件。此结论尚未计数。
* `Saddle.FR_eq` 和 `Saddle.Closes.rev` 把反向首达及闭轨通过时间反演和 x 反射变为参数 (B,k,−α,−b,−δ) 的正向首达及闭轨。`Saddle.Law.D_eq`、`Saddle.Law.D_deriv` 给出两侧真实导数对数之差和高度导数，扣除 (n−1) log(E−Q) 后各自余项延拓到边界为 C³。
* `Saddle.diff_limit` 由严格可微性证明反射参数之差除以 ‖(α,b,δ)‖ 的方向极限。`Saddle.Law.var_B`、`Saddle.Law.var_E`、`Saddle.Law.var_n` 核验三项一阶变化。`Saddle.balance_limit` 允许左右两个正间隙之比任意，用对数均值控制误差。`Saddle.Law.orientation` 证明固定负基点的相应邻域内，非可逆参数且有一个实际闭合零点时，两侧定义域交集中每个 D=0 都有 b D′<0。

### 定理 1 的固定负基点等式

* `oriented_count` 在完整闭区间上允许端点为零点。由严格负的共同穿越方向推出至多一个零点且为单根。`Saddle.counted_oriented` 与 `Saddle.tube_oriented` 使用真实首返的消失阶、计重数的 Rolle 定理和任意有限个极限环的最高点，给出总重数上界。
* `Saddle.localize_turn` 用闭半球的紧性、原大圆距离和有限图形上的转点方程，把单侧细管内所有高转点限制在 (1+d)/d 的任意给定邻域内。与 `boundary_tube` 和 `capture` 合用，覆盖管内全部周期轨。这里 d=−2B>0，原图形为 F(d/2)。
* **`negative_upper_tube`、`negative_upper`、`fixed_negative`** 对一切充分靠近 0 的固定负基点，证明存在依赖基点的管半径和十二系数邻域，在其中 N≤2，并且 cyclicity(B)=2 且保持第一分量 x² 系数 B 的双曲环序列达界。上界无双曲性假设。
* **`theorem1_iff_uniform_upper`** 证明定理 1 与原十二系数空间中 H 的统一计重数上界等价。固定负基点已经解决，统一上界仍缺证明。

### 联合极限所需的截面正则性

* `Fiber.iteration` 用全局一致的几何级数控制函数迭代，`Fiber.Approx.comp_bound` 只在出现余项的方向上估计外层导数。`Fiber.Skew.regular` 证明在基映射导数范数≤2、截面变量收缩率 ρ 满足 ρ·2ⁿ<1、远处导数恒定时，方程 u(x)=Q(x,u(x),u(f(x))) 的有界连续解为 Cⁿ。此处两映射在全空间 Cⁿ，收缩控制只在含有解值的指定闭球上要求。证明先建立 Lipschitz 性，再构造连续导数并逐阶验证线性化方程。这里尚未取得原方程在慢区的投影。
* `Fiber.Step.exists_graph` 与 `Fiber.Step.regular` 允许下一步基点 Φ(x,u(x)) 依赖未知截面。给定有限维实空间上的 Cⁿ⁺¹ 映射 Φ、G，若 ‖DΦ‖≤2、‖DG‖≤a、G 有界、0≤c≤a、6a·2ⁿ<1，且在基点范数足够大时 DΦ 为只作用于基变量的固定线性映射、DG=0，则 u(x)=G(x,u(x))+c u(Φ(x,u(x))) 存在有界的 1-Lipschitz 解，并且任何 1-Lipschitz 解均为 Cⁿ⁺¹。
* `Fiber.exists_finiteSolution` 和 `Fiber.local_track` 证明沿整段解的有限阶参数依赖。闭区间上的唯一性给出 `Fiber.track_shift`。由紧初值集上的一致延拓和外部显式线性解，`Fiber.Family.step` 对足够小的参数证明时间 T 映射符合图变换的全部界。
* `Fiber.Family.graph` 对任意预设阶 n+1、任意给定正界 ε，证明线性场 (x′,v′)=(Dx,v) 的 Cⁿ⁺¹ 紧支撑扰动在充分小参数下有全局 Cⁿ⁺¹ 的 1-Lipschitz 不变图，范数≤ε。基流满足 exp(−t)‖x‖≤‖A(t)x‖≤‖x‖（t≥0），包括全部静止或最后一维以单位指数衰减两种情形。证明先用任意离散步的垂直距离增长排除脱离，再由连续时间平移证明原场切向恒等式。所有前向存在且法向分量有界的解，其初值必在图上。这里的正法向单位增长率用于原稳定方程的逆时间。
* `Fiber.local_graph` 在给定紧集上构造延拓和截断，局部只需场在零参数的紧集各点光滑，取值与给定线性场相同。`Fiber.param_graph` 将任意有限维参数作为静止坐标加入基流，证明可选取一张对参数、基变量共同 Cⁿ⁺¹ 的图。其切向恒等式在统一参数邻域、紧集每点成立，且指定法向闭球内的平衡点必位于图上。`Fiber.divide_smooth` 给同一个差商函数在零截面及其附近各点的 Cⁿ⁺¹ 结论，原函数需有 n+2 阶。
* `Fiber.Rates.projection` 证明论文引理“一个强方向”的投影及线性化部分，适用于已将图平移至 w=0 的方程 y′=D(p,y,w)Z(y)、w′=−L(p,y,w)w。紧集 K 上给定 Z 的局部流 φ，p=0 时 D(0,y,0)=0、L(0,y,0)=1 在 K 附近成立。输入速度、方向和局部流在所用点 Cⁿ⁺²，输出 θ、τ 共同 Cⁿ⁺¹，在 w=0 同为零。对充分小的 (p,w)，所有 y∈K，变换 Y=φ(y,θ)、v=w exp(τ) 将向量场推到 Y′=D(p,Y,0)Z(Y)、v′=−L(p,Y,0)v，时间不变。实际证明是将 w 写为 a t，再将 θ、τ 写为 t 乘两个未知函数。两差商联合构成 `Fiber.transport`，基流在极限时只有 t′=−t，两未知函数满足单位增长率的图方程。
* `Fiber.compact_inverse`、`Fiber.Projection.inverse` 由导数无核和紧集上的单射性给出同一张 Cⁿ⁺¹ 逆图，左右逆恒等式在整个紧集附近成立。`Fiber.InverseAt.pullback` 证明逆映射将已推到的切向量送回原切向量。下一项是对实际底部方程验证这些条件及其角点因子。

### 底部角点和水平运动

* 本节将论文的底部尺度先取为一个足够小的正常数 c，取 h=c m、原系数 b=c b₀、B=c²g、α=c m a、k=(c m)²K。在左半平面 u=−1/(c x)、χ=m/(m+u)、V=c²u(m+u)q。这样投影出口 U=1 在图上的原坐标为 −1/c，剩余常规段有固定长度。之后可以在积分中另作尺度代换。右侧通过反射逆时间。每个光滑性结论可先任意指定有限阶。
* `Horizontal.solve` 在任意给定的有界闭盒上给出两个联合光滑的系数函数 A₁、A₂，范数≤1/2。直接对这两个系数解图方程，得到 Γ=c³δu²[m(1+A₁)+u(1+A₂)]。`Horizontal.graph_tangent` 核验不变性，`Horizontal.deviation_eq` 核验 w=V−Γ 的精确速度。`Horizontal.pi_factor` 和 `Horizontal.decay_factor` 给出在物理曲面上的两项速率、包括角点的显式光滑余项因子。
* `Horizontal.chart`、`Horizontal.Chart.valid` 证明存在同一坐标变换及逆变换，在所取紧集内部任意子紧集上，有一个统一的 (c,V) 或 (c,v) 邻域使双方逆等式、正反向量场变换、两映射的光滑性同时成立。投影保持物理曲面，法向速率在充分小 c 下处于 (1/2,2)。
* `Horizontal.plane_jet`、`Horizontal.Chart.Valid.plane_back` 证明逆回原平面的导数为 c u 乘以真实二次场在对应点的值，条件是物理关系、m>0、c>0、投影 U>0 以及已证明覆盖的坐标域。实际 u>0 且 x<0。`Horizontal.graph_height` 给出角点处原 q 高度的精确因式分解。
* `Horizontal.strips` 从给定紧集导出统一有效宽度，`Horizontal.Chart.flight_deriv` 核验指数积分解，`Horizontal.Strip.passage` 给出真实原场解段。若 0<l<r，0<v≤ε 且 [l,r] 上 Uπ(U)>0，则从投影入口 (l,v) 起，到达投影出口 (r,v exp(−∫Λ/(Uπ)))，整段 x<0。这里 0<c、0<m，χ=m/(m+U)。
* `Horizontal.Strip.chamber_closed` 通过将回到平面的定义关系交叉相乘，证明 0<U≤r、|v|≤ε 在原平面的逆像区域是闭集，U=0 不会引入有限边界点。`Horizontal.Strip.blocked` 证明 [l,r] 上有任意一点满足 Uπ(U)≤0 时，任何从入口出发、在给定时段上存在的原场解都在整个时段内保持 x<0。证明允许阻断点右方另有可行区间，且不要求二次场全局完备。
* `Horizontal.Strip.necessary` 对真实底截面首达给出必要条件。`Horizontal.Strip.hit` 和 `hit_iff` 在出口的最后一段具有无提前接触的底截面首达时给出等价性和首达高度公式。该最后一段的存在另证。
* `Horizontal.central_base` 和 `central_pos` 在固定横截面到 x=0 的基准段上核验首达及横向严格正导数。`Horizontal.exits`、`Exit.clear`、`Exit.tail_positive` 证明出口上末段的真实首达、光滑依赖及其正因子。由 `Exit.floor_split`、`Exit.factor_c`、`Exit.factor_pos`，图上的首达高度等于 δ 乘一个严格正的光滑因子。这里用于符号和一致下界，尚未给出高斯积分常数。
* **`Horizontal.domain`** 对任意固定的缩放极限 (a,K) 及任意预设有限正则阶，生成一张坐标图。对一切充分小的固定 c>0，存在 ε>0 及 (m,a,K,b₀,g,δ) 在 (0,a,K,0,0,0) 的邻域。对其中每个 m>0 的参数、每个投影入口 0<l<1、0<v≤ε，从该点对应的真实二次场平面初值能首达底部，当且仅当整段 [l,1] 的 Uπ(U) 为正。成立时高度等于图上基准值加 v exp(−∫Λ/(Uπ)) 乘正因子。这个命题已经去除末段首达的外加条件。它从入口开始，尚未包括高转点到入口的上弧。
* **跨越阻断点的光滑零延拓**。这里另证一个输运公式，绕开对发散积分反复求导。任取正整数 N 和光滑阶，再缩小一次可取的 c。由 `Horizontal.weight`，在包含出口外 [1,2] 的盒上有联合光滑函数 H，满足 π D_Z H=(Λ−Nπ)H−ρ，ρ 在 U≤1 时为零、U=2 时为 1，且 |H−ρ|≤1/2。物理射线上 E(U)=UᴺH 满足 UπE′=ΛE−Uᴺρ。这里 H、E 为本证明的辅助函数。
* `Horizontal.vanishing_max` 与 `Horizontal.Weight.stopped` 在 Uπ≤0 的阻断点之前对 E² 用最大值原理得到恒零，允许阻断点退化。`Weight.comparison` 证明通行时 E(l)=exp(−∫Λ/(Uπ))E(1)，在 [1,2] 上积分因子乘 E 不增，从而由 E(2)>0 得极限参数的 E(1)>0 及其邻域结论。
* **`Horizontal.smooth_tail`、`Weight.split`、`Weight.remainder_c`、`Weight.Valid.physical`、`Weight.Valid.real_hit`** 给出同一光滑尾项。任取 n,N≥1，先构造图和 H，再对任意充分小的固定 c，取 ε>0 及参数邻域。入口 l=m y、χ=1/(1+y)，入口法向量 V 可任取，光滑性结论要求它在所论点 Cⁿ⁺¹。尾项 T=Φ(V E(l)/E(1))−Φ(0) 可写为 (m y)ᴺ 乘在每个极限参数、有限 y≥0 处联合 Cⁿ 的余项。在 m>0、0<l<1、0<V≤ε 时，受阻则 T=0，可通行则 T>0 且实际首达高度为 Φ(0)+T。Φ 为从投影出口到真实底部的末段映射。此处尚无高转点输入或两侧比较。
* `Horizontal.Chart.speedIn_exact` 证明投影入口处的精确速度。令 V 为入口投影法向量、vₑ 为出口量，L=Λ+π yV′/V。对通过 `Weight.valid` 得到的参数，`Weight.Valid.tail_law` 证明 π yT′=Φ′(vₑ)vₑ L，在 π=0 时也成立。`Weight.regular_base` 对任意正的光滑入口数据核验 L 和 Φ′ 的邻域正性。
* **`Weight.Valid.J_law`、`Weight.Valid.reciprocal_eq`、`Weight.Valid.oriented`** 证明有真实通行时 T′>0，J=−d log(yT′) 的 yJ′<0，且 −1/(yJ′)=(π/d)/D。D 是论文式 Pexact 的分母。`Weight.denominator_near`、`Weight.reciprocal_sign` 证明 D 在极限处为 1、邻域中为正且联合光滑。因此延拓公式与入口速度同号同零点。它的正性不能排除入口和出口之间存在阻断。`Weight.reciprocal_edge` 核验 y=0 时的值为 B/(d(1−B))。
* **`Horizontal.Settings.stretch_real`、`Weight.reduced_eq`、`Weight.reduced_zero`、`Weight.reduced_c`** 取论文尺度 H=c r，d=H²，h=H m，b₁=b/H，g=B/H²，注意左边 b₁ 是论文中带横线 c 的相反数。给出保留相同五个场系数的恒等式，且延拓的倒数在 r=0、δ=0、有限 y≥0 处对所有变量共同 Cⁿ（入口 V 需要 Cⁿ⁺²）。整个 r=0 面上的函数恰为 (my)²−b₁ my+g。因此可在这个尺度读取任意预设阶的极限导数。这里还没有计算作用积分的极限或用上弧确定入口。
* `Horizontal.Chart.rate_split` 将 d 倍真实积分核精确分为二次多项式项、两个对数导数以及含 δ 因子的项。令 m₀=h/c、r=H/c，P₀(u)=u²−(b/c)u+B/c²。若 0<m₀≤r，入口至出口 P₀≥ρ(u²+r²)，则 `Chart.uniform_error` 给出对充分小 |δ| 的实际通行速度正性，以及积分误差≤C|δ|。ρ、紧盒和固定 c 决定常数，允许 m₀/r 任意小。`action_variable` 把二次项积分化为从 r 到 1/(my) 的 t/(1−b₁t+g t²) 积分。
* `Saddle.primitive_local` 用牵涉的闭区间上各点的联合光滑性推出变上限积分的联合光滑性。`Horizontal.ordinary_iff` 和 `Ordinary.strong` 给出普通入口的等价半直线条件和邻域一致下界。
* **`Horizontal.ordinary_passage`、`Weight.ordinary_limits`** 处理 H=h、y>0、极限 s²−b₁s+g 在 [y,∞) 严格正的情形。取入口的投影法向量 v 为充分小的固定正数。对每个充分小的正 r 及邻近缩放参数，从 `Weight.initialPoint` 对应的真实平面点出发首达底部。两量 −d log T 与 J 的共同极限是从 0 到 1/y 的 t/(1−b₁t+g t²) 积分。分别扣除与侧别无关的 2d log r 及 2d log r+d log d 后，余下为联合 Cⁿ 光滑部分加一个绝对值≤C|δ| 的共同误差。零漂移时误差恒为零。此处保留的是非零漂移下的函数值误差，未声称它的参数导数满足同阶界。这个入口截面还需同高转点出发的上弧拼接。
* **`Horizontal.large_passage`、`large_pair`、`Weight.compare`** 在 H 比 h 大、m=h/H→0、g=1、|b₁|<2 时建立同一场两侧的作用差极限。左侧采用上述场，右侧采用经 `Settings.flip_actual` 核验的反射逆时间场。选择公共的 c 和投影法向量 v>0。在有限的左、右入口 y、z（极限可为零）下，−d log T 和 J 的右减左差各自扣除 (d−1)log(z/y) 后，都趋于 πβ/√(4−β²)，这里 β=−b₁。如此保留对数系数，无须假定入口比值有界。
* `large_action`、`Chart.large_split` 通过 1/t 换元分出 log m、log y。`Weight.large_smooth` 给出扣除显式对数后光滑主项的联合 Cⁿ 延拓，`Chart.large_near` 处理非零漂移值误差。角度积分由 `angle_sub` 和 `angular_derivative` 验证，利用两个反正切端点的乘积等于 1。这些结论尚未覆盖 |β|=2 的极限或高转点到入口的轨道。
* `Horizontal.Chart.limit_open` 对实际允许通行的任意收敛族证明极限二次多项式在整个入口之后非负。`Chart.large_restrict` 与 `positive_normalization` 在 m→0 且同一场两侧均开通时推出 b₁²≤4g，因而初始系数归一化强制 g>0 和 |b₁/√g|≤2。
* `Horizontal.Strip.log_loss` 由紧盒上 D_Z π 的小量界控制入口 log π 的负部，损失至多半个指数加出口项。`Strip.log_barrier` 从根 a 右侧的 [a+η,a+1] 给出对数积分下界，不使用根的非退化性。`Chart.cost_diverges` 证明沿实际允许通行的族，若极限多项式在入口或之后有任意正根，则 d 乘积分趋于正无穷。
* **`Horizontal.stop_near`、`Weight.Physical.actual` 和 `Weight.Near.diverges`** 构造真实入口及其通行公式，在上述有正根的同一情形证明 J、−d log T 同时趋于正无穷，包括双根。在 m→0 时此结论本身没有扣除两侧共有的发散项。
* **`Horizontal.stop_pair`、`Weight.Near.critical_pair` 和 `Weight.Near.critical_negative`** 处理 m→0、g=1、左右有限入口、允许两侧通行的临界情形。对两种作用量均在右减左后扣除 (d−1)log(z/y)。当 β=−b₁ 趋于 +2 时结果趋于正无穷，当 β 趋于 −2 时趋于负无穷。证明使用 `reference_entrance` 在入口精确去掉共有的发散量，有阻断风险一侧先比较到 r/4，剩下的一段按 `Chart.cost_diverges` 发散。另一侧比较到出口，扣除后有一致上界。此处和 `Weight.compare` 均对实际参数族的两个投影入口断言，尚需由给定高转点生成这两个入口。

### 有限高转点的上弧

* 先固定缩放参数 a、K。沿左侧极限方程取 s=−X/(1+KY)，D(s)=1+a s+K s²，I(s)=∫₀ˢ t/D(t) dt，E(T)=∫₀ᵀ dt/(1+Kt)。`UpperArc.solve_I` 对每个 e>0 证明在从 0 开始的正区间中有唯一 s 满足 I(s)=e。若该分支有界则在首个非正点之前用对数下界，无界时也有对数下界。两者都已核验。
* **`UpperArc.root_c`、`energy_ode`、`Regular.foot_c`、`Regular.foot_deriv`** 对 T>0、1+KT>0 证明 y=1/s（e=E(T)）联合光滑，dy/de=−y(y²+a y+K)，且括号中的二次式严格正。该公式允许 a 为任意实数，反射时变号。
* `UpperArc.Clear.trace_deriv` 使用无须除以 K 的指数原函数公式，证明从 (0,T) 到 (−1/y,0) 的整段极限轨道，速度为 (−1+aX−KY,X)/D(s)。`Regular.height_pos`、`Regular.trace_left` 核验中间段 Y>0、X<0。`Clear.draw_c` 核验包括出口在内的联合光滑性。此处仍是极限方程。
* **`UpperArc.Section.sections`、`Cut.transverse`、`Section.exact_label`** 取足够小的固定 c>0，再固定充分小 v>0。在极限上弧末端之前，水平图的投影法向坐标横截 v。对 (a,K,T,s) 的开邻域内所有极限上弧，投影的水平标签都是精确的 y。证明核验 `encode_jet` 中包含角点坐标 χ 的速度变换，再证明投影后 χ 沿弧恒定，利用 Y=0 端点定值。`Section.read` 在正尺度下将同一套入口变量还原到实际平面点。正尺度的弧到截面的存在另证。
* **`UpperArc.entrances`、`Entrance.nearby`、`Entrance.slope`** 对任意实数 a、K 和满足 1+KT>0 的 T>0，对每个包含基点的所建水平图及充分小 c>0、再取充分小固定 v>0，构造联合 Cⁿ⁺¹ 的入口标签 L(p,T)。零尺度面上它在 (a,K,T) 邻域恒等于 y，并有 ∂T L=−y(y²+a y+K)/(1+KT)<0。正尺度 m>0 时，原场 `p.actual c` 的真实正时间轨道由高转点 Q=T/(cm)² 到入口 `b.read c p (m*L) v`，全段 q>1。故两端能否首达底部等价，首达点相同。
* `Fiber.Arc.local` 从开集内单位时间参考解导出联合有限阶光滑的端点映射和在闭区间两端也有普通导数的实际解。由轨道像并集紧性给出唯一性。`UpperArc.original_jet`、`return_jet` 核验含常数与漂移项的原场恒等式，`trial_c`、`actual_arc` 给出正时钟变换，`Section.Cut.duration` 由横截性在开域内解出时间。
* **`UpperArc.pair`、`both_near`、`Side.Good.domain`、`Side.Good.value`、`Side.Live.dFL`** 在有限内部极限高转点两侧取同一图和共同 v。对充分近的正尺度实际参数，左射击能首达当且仅当入口后速度处处正，也等价于光滑尾项严格正。首达时 FL 等于图底值加尾项，阻断时尾项为零。尾项在开通邻域的导数和由 T 到原来的 Q 的导数均已核验。右射击由 `Saddle.FR_eq` 在同一场上取得。两侧首达同时存在的条件等价于两尾项都严格正。
* **`UpperArc.Both.derivative`、`Both.gradient`、`numerator_c`、`numerator0`、`Both.numerator_sign`** 给出式 (D)、(N) 的有限内部版本，随高度递增的变量取 T。令 u=−L_T/L，d=(cr)²，D=J_R−J_L+d(log u_L−log u_R)。分子为 u_R P_L−u_L P_R+d P_R P_L ∂T(log u_L−log u_R)。这里 P 是 `Weight.reduced`，联合 Cⁿ 延拓到极限层和阻断处。在两侧开通的正尺度下，原场 ∂Q D 是分子的严格正倍数。分子极限由 `leadingN` 给出。尚需分析分子的零点及方向。
* `UpperArc.open_near` 在上述邻域把两侧通行提升为 `Params.openTurn`，包括提前碰到闭截面的排除、两个横截速度的正号、上转点的正规性。无需闭合假设。`UpperArc.exact_center` 在零漂移和相位缺陷为零时证明每个如此开通的转点都闭合，D 在其邻域恒为零。使用 `Params.LV.closed` 的第一积分，不预设中心族中已知一条闭轨。
* `UpperArc.Side.ordinary` 和 `finite_c` 在 H=h 且半线上极限二次式严格正时，给出任意近的正尺度高转点上该侧真实通行，以及 J−d log u 与联合光滑部分加公共对数项之差绝对值≤C|δ|。光滑部分在零尺度的值恰为 `ordinaryValue`。
* **`UpperArc.Finite.drift`、`Finite.opens`** 在原参数族 p→0、h→0⁺、α/h→a、k/h²→K、h²Q→T∈(0,∞)、1+KT>0 时，对任给的自然数 N，最终一旦 Q 是该场真实闭合转点，便有 |δ|≤h^N M_ph。这里不限制 b/h 和 B/h²，不要求 M_ph 与某一尺度具有可比下界。该族最终在 Q 处正规，两侧可达和两侧横截开通等价。这里只证明有限内部闭合转点的固定幂结论，尚无三种端点的相应结论及引理中的变指数。
* `Center.axis_both` 由半线正性保证第二中心族的两侧实际到达。`Center.vanish_symmetric` 在可逆轴上同时处理两侧通行和两侧阻断。`Defect.three_factors` 在给定参数集合上用两个逐次光滑除差。`Center.factors` 令尾项差扣掉任意尺度幂后分别提取 δ、A、aG，其中 c 是固定图尺度，m=h/c，A=(b+αq₀)/c，G=(B−Bstar)/c²。`Center.defect` 给出 M_ph=c|A|+c³m|aG|，`Center.relative` 用图底值之差的正系数吸收 δ 项，未除以 M_ph。
* **`UpperArc.product_pos`、`gap_pos`、`S₁_positive_deriv`、`S₁_pos`、`sNorm_continuous`** 在全部实数 a、K 和所有 e>0 上，左右足点 l、r 随 e 严格下降，K+rl>0。差商 (r−l)/a 光滑延拓且严格正，S₁=(1−(r−l)/a)/(K+rl) 及其对 e 的导数都严格正，S₁ 在零能量处联合连续地延拓为 0。使用积分解的严格比较、差商微分方程和倒数坐标的连续性，无须在此引入渐近展开。
* **`UpperArc.Safe.D₀_eq`、`Safe.D₀_deriv`、`Safe.firstMoment_lt`、`Regular.leadingN_one`、`Regular.leadingN_zero`** 给出普通区主项和分子恒等式。代码 A₀=b+a（与论文的 c−a 反号），C₀=a(g−K)。在区间两侧极限慢二次式严格正时，D₀=−A₀∫W−C₀∫WS₁，0<∫WS₁<S₁(e)∫W，两个积分联合连续。归一化 m=1 时极限分子是正因子乘 (−A₀−C₀S₁)，在 m=0、g=1 时是同一正因子乘 (−aS₁)。这两条分子恒等式本身不要求慢二次式严格正。此处尚未把首项定向推广至任意逼近中心的原场族。
* **`UpperArc.zero_face`、`BothOrd.estimate`、`BothOrd.vanish`** 在同一入口图中对邻近的所有归一化参数核验零尺度限制式。正尺度普通区内真实开通，真实 D 与光滑比较之差绝对值≤C|δ|。δ=0 且 M_ph=0 时，光滑比较和分子都精确为零。
* **`Center.ordinary_coefficients`** 对 m=1、r=h/c 的有界普通区归一化，取 A=b/h+(α/h)q₀、a=α/h、G=(B−Bstar)/h²，M_ph=h|A|+h³|aG|。在任一有限普通极限处，光滑比较与导数分子各自等于 A、aG、δ 的线性组合，系数联合连续。零尺度前两列为 (−∫W,−∫WS₁) 与 (−factorN,−factorN·S₁)，行列式严格正。这里 b 是原场参数。先除去尺度 r，再沿两中心轴除差，中心恒等式只在正尺度使用。
* **`UpperArc.Finite.ordinary`、`Finite.ordinary_sign`** 核验普通区引理有界尺度下的真实零点方向。对任意滤子上的实际参数和原高度，假设 p→0、h→0⁺、α/h→a、k/h²→K、h²Q→T>0、1+KT>0、b/h→b₀、B/h²→g，且 y²−b₀y+g 在 [l,∞)、y²+b₀y+g 在 [r,∞) 严格正。则最终原场两侧横截开通，若 M_ph>0、|δ|≤M_ph 且 D(1,Q)=0，则 α(B−Bstar)∂Q D(1,Q)<0。若 α≥0，则 α>0、B≠Bstar 且零点简单，B<Bstar 时上穿，B>Bstar 时下穿。无需先假设 D 的零点来自闭轨。此条只涉及有界普通区的零点方向，尚不涵盖尾项的归一化 C¹ 极限。
* **`UpperArc.Finite.large`、`Finite.large_sign`** 核验普通区引理大尺度下的真实零点方向。沿有限内部极限，若 H→0⁺、B=H²、h/H→0、b/H→β、|β|<2，则最终 B>Bstar 且两侧真实横截开通。α≥0、M_ph>0、|δ|≤M_ph 时，D(1,Q)=0 蕴含 α>0 和 ∂Q D(1,Q)<0。`Far.estimate` 先抵消公共对数，`Far.determinant` 在 a→0 时处理角项和上部足点的差商。仍未包含 |β|=2 或两侧都遇慢零点的情形。
* **`UpperArc.Finite.bounded_type`、`Finite.large_strict`、`Finite.large_directed`** 对两侧真实通行的 D 零点，规范化的慢二次式在两条半线上均非负。仅一侧有零点时，`test_left_stop`、`test_right_stop` 分别给出真实 d log 导数比趋于负无穷、正无穷，内点二重慢零也适用。若大尺度满足 |β|=2，`test_critical` 在抵消公共项后仍给出发散。因此大尺度零点强制 |β|<2。有界尺度零点除普通区外只剩 `Touch`，即 b₀=l−r 且 g=−rl<K，此时两侧都在足点遇单根。
* **`UpperArc.Twin.positive`、`UpperArc.Finite.twin_sign`、`Finite.bounded_directed`** 在两侧真实通行且 D(1,Q)=0，α≥0、M_ph>0、2|δ|≤M_ph 的有限内部极限下，若 b/h→b₀、B/h²→g，则最终 α(B−Bstar)∂Q D(1,Q)<0。双侧接触时更有 α>0、B<Bstar 和 ∂Q D>0。证明在固定内切点控制真实 D，分子在接触处除以正因子，保留对 (a,b₀) 的一阶误差及其高度导数。若末端未得正方向，两侧分母沿内侧路径的线性上界会推出与切点界矛盾的对数增长。允许两侧分母以不同比率趋零。
* **`Scale.select`、`UpperArc.Finite.dominant_pos`、`Finite.direction`** 取消 b、B 的所有相对尺度限制。对任意滤子，p→0、h→0⁺、α/h→a、k/h²→K、h²Q→T>0、1+KT>0，最终只要两侧真实到达、D(1,Q)=0、α≥0、M_ph>0、2|δ|≤M_ph，就有 α(B−Bstar)∂Q D(1,Q)<0。先以 L=max(h,|b|,√|B|) 取紧极限，h/L→0 时仅由实际到达即可推出 B/L² 极限严格正，继而改用 √B。
* **`UpperArc.uniform_estimates`、`Saddle.rev_D`、`UpperArc.band_orientation`、`UpperArc.band_mass`、`UpperArc.band_tube`** 已证有限内部区统一计重上界。对每个固定 C、0<ε≤1，存在 ρ>0 和参数原点邻域，使所有该邻域内的原场 Y 在球面管 Uρ(H) 中满足 |α|√Qmax≤C、−1+ε≤kQmax≤C 的极限环按真实首返重数之和≤2。允许 α 任一符号，允许任意 b、B 随参数接近零，允许无限集并取有限子和上确界。只在最外闭轨取漂移估计，由内向封闭性和真实通行推到整段。完整上界 3 仍需处理趋于上端点的转点及跨区合计。
* **`Ramified.law`、`Ramified.Flight.raise`、`Ramified.choose_power`** 对有限维参数和任意正鞍点比，给出已拉直方程 u′=u、v′=−r(p,u,v)v 的实际整段解及过渡映射，r 在基点 C¹¹。取 J 使 J r₀>30，入口 (tᴶ,v) 到出口 (Uᴶ,v t^(J r(p,0,0)) C(p,t,v))，其中 C>0 且在 t=v=0 联合 C⁸。中间轨道包含在任意预先指定的鞍点邻域。先对独立的比值 t/U 延拓，恢复真实坐标和正变时。该条本身尚未指定二次场的鞍点。
* **`UpperArc.Peak.Cap.regular`、`Peak.Frame.eigen`、`Peak.Frame.flight`** 在 K→−1、a 有有限极限时，两侧共用一个移动鞍点高度 E。局部正规条件与 T<E 等价。令 y=E−Y、v=−X−h³δ/Y，除以 Y 后有 y′=v 和精确的二次速度方程。以两条实际分离曲线的有向距离同时拉直，证明变换局部可逆、收缩率与扩张率均为正且在鞍点的比恰为负斜率绝对值除以正斜率。正时间变换后，拉直方程的局部运动给出原场整段 q>1 的解。
* **`UpperArc.Peak.Frame.transit`** 取 J 足够大且固定，转点的缩放高度为 E−tᴶ、t>0，从真实转点到固定扩张距离 Uᴶ 的截面，收缩距离恰为 t^(J(1+κ(p))) A(p,t)。κ 为上述鞍点比，A 联合 C⁸ 且基值为正。证明先沿实际转点把两条分离曲线的距离同时提取 tᴶ，再用 `Ramified.law`。外段到水平投影截面的连接另证。
* **`UpperArc.Section.offset_factor`、`Bridge.arc_off`、`Bridge.passages`** 对 l>0、l²+al+K=0 的任意极限直线 X=−(1+KY)/l，从线上 Y=T>0、1+KT>0 的点及其开邻域，构造到固定小正法向截面的真实上段和联合光滑投影。极限场中偏移 X+(1+KY)/l 沿流乘 e^(−lt)，截面足点等于 l 加上初始偏移乘严格正的光滑因子。所得原场段从头至尾 q>1。
* **`UpperArc.Peak.Frame.profile`、`Peak.Cap.reflect`、`Peak.pair`** 选定同一水平投影和同一正整数 J，证明两侧真实上段从同一移动转点到投影截面的足点各有表示 l=l_*+t^(J(1+κ))A，A 联合 C⁸ 且基值正，l_* 联合 C¹⁰。由鞍点方程的唯一性核验左右 E 相同。极限 a=0 时两侧在各自反射参数中取完全相同的延拓。
* **`UpperArc.Peak.both_near`、`Shot.Live.dFL`、`Both.comparison`、`gap_exact`** 在真实正规转点 t>0 处，通行等价于两侧尾项均为正，单侧也等价于相应整段慢条件。以 z=−J log t 计，uᵢ=−∂z log lᵢ=t^(J pᵢ)Uᵢ，Uᵢ 联合 C⁷ 且基值正。原始高度下 −∂Q Fᵢ=dot(Tᵢ) uᵢ (cm)²/tᴶ，故 D=J_R−J_L+d((p_R−p_L)z+log U_L−log U_R)。指数差恰为真实鞍点阻尼乘光滑正因子，基值 √(a²+4)。
* **`UpperArc.Triangle.jet`、`Triangle.projected`、`Triangle.exact`、`Bridge.aligned`** 在精确中心代数关系下，1+τY+lX=0 是实缩放向量场的不变直线。设 β=b/h，l 为 l²−βl+B/h²=0 的正根，极限 2l−β>0。沿实际直线，以 u 表示水平投影的逆横坐标，有 −Y du/dY=c²u(u−ml)(u+ml−mβ)。由 (u−ml)² 从 0 起非增，推出 u=ml。正尺度的正规上段从此线上出发，到达公共截面的投影足点严格等于 l。
* **`UpperArc.Peak.Frame.triangle`、`Peak.Frame.Profile.aligned`** 对满足不变三角形精确代数关系的有限上鞍点，拉直坐标中收缩距离为零的轴映到实际不变直线。沿此轴的线性余量 F 满足 uF′=AF，A<0，故 F 恒为零。接上正规段后，正尺度端点足点 l_* 恰等于慢二次式的正根。
* **`UpperArc.Peak.open_near`、`Center.triangle_axis`、`Peak.Shot.star_axis`、`Peak.axis_both`、`Peak.axis_exact`** 在真实参数下，第二中心轴 b=−αq₀(k)、B=Bstar(k)、δ=0 确实满足不变直线的精确代数关系。每个正尺度内侧正规转点的投影足点严格超过慢正根，直至出口的慢速度处处正，故真实两侧均横截开通，f=0 且 D 在其邻域恒为零。一般参数下亦证两侧真实命中等价于横截开通，未预设命中。
* **`UpperArc.Peak.relative`、`Peak.Limit.drift`、`Peak.Limit.opens`、`Window.select`、`uniform_control`** 现已在整个有界窗口 |α|√Q≤C、kQ≤C 统一证明真实通行等价于横截开通，且每个闭合解满足 |δ|≤Q^(−N/2)M_ph。对每个 C 和自然数 N 取得同一个原点邻域及充分高的阈值，允许 b 和 B 的任意相对尺度。此处仅要求正规转点，不要求 1+kQ 与零分离，尚未在鞍点端区证明 D 的计重方向。
* **`UpperArc.Peak.Both.gradient`、`Shot.decompose`、`Both.numerator_eq`、`Peak.expand`、`Peak.coeffs_c`** 在任一实际开通的转点，∂Q D 乘两侧正分母等于正因子乘分子 N。即使端点越过慢零点，也可用带符号的 L、R 表示实际分母为 L+yP_L、R+xP_R。此处 x=t^(J p_R)、y=t^(J p_L)。精确分解 N=xL U₁−yR V₁+dW R L+xy E，后续用到的 U₁、V₁、W、E 在尺度零面仍联合 C⁶。尚未据此给出 N 的符号序列。
* **`UpperArc.Peak.Match.equal`、`Peak.endpoint_zero`、`Peak.mixed_zero`、`Peak.mixed_factors`** 对称时带符号的光滑延拓在慢零点外仍相等。第二中心轴上，正尺度两端值恒零，实际 D 在正规内侧恒零，故分子中的混合项 E 也恒零。由两次光滑差商，在有界慢尺度的整个内侧邻域有 E=A U+aG V+δ H，三个因子联合 C⁴。
* **`UpperArc.Peak.Shot.directL`、`Shot.directR`、`Peak.endDiff_coeffs`、`Peak.endOdd_coeffs`** 在有界慢尺度下，L 和 R 关于 (A,G,δ) 的连续系数精确分解前两列分别趋于 (−l,1)、(r,1)，l=pos(−a)、r=pos(a)。更强地，R−L 和 aL 关于 (A,aG,δ) 的连续系数前两列趋于 (r+l,0)、(−al,1)。允许 A、G 同时趋零及 a→0。
* **`UpperArc.Peak.balanced`、`Peak.Balanced.polar`、`Peak.Balanced.solve`** 在 M_ph>0 且 |δ|≤M_ph 的有界尺度序列上，δ 可精确写成 A 与 aG 的线性组合，两系数均趋零。两端值同非负推出 G>0，同非正推出 G<0，因而不可能同时为零。由 (R−L,aL) 反解 (A,aG)，逆矩阵趋于显式可逆极限，系数沿同一场不随转点变化。
* **`Saddle.Lift.slope`、`UpperArc.Peak.Balanced.mixedControl`** 对任意满足上述小漂移条件的有界尺度族，沿每个固定场都有 E=(R−L)E₁+aL E₂。两个因子均由收敛参数和 t 的联合 C² 函数给出。相关恒等式在同一个正 t 邻域成立。
* **`UpperArc.Peak.Ratios.divide`、`Ratios.gapZ_limit`、`Ratios.W_div`、`Ratios.from_large`、`Ratios.factor`** 设 a/ρ→j、β/ρ 收敛、δ/ρ→0，ρ>0 有限收敛。指数差 λ 除以 ρ 趋于 j√(a²+4)，W/ρ 在 t=0 有同样的极限。用两侧幂 x,y 表示，N 恰为正因子 V 乘 xL(1+ρA)−yR+dρRLC，V、A、C 均为收敛参数和 t 的联合 C² 函数，1+ρA 严格正，j>0 时 C 的基值严格正。通过 `ScaledMixed` 分别接入已证的有界尺度与较大慢尺度余项分解。
* **`UpperArc.Peak.Three.form_deriv`、`Three.increasing`、`Peak.shape`、`Ratios.increasing`** 在 j>0 的可比尺度，取任一已经分解混合项的收敛参数族，存在同一 ε>0，使每场的 0<t<ε 上 N 为可微正因子乘 H(t)，H′=正因子·L·(T(t)−dR)，T>0、T′>0。端点异号时给出 H 的严格符号，其中 R≤0≤L 一侧使用真实正分母。此处尚未计算 D 的计重总数。
* **`UpperArc.Peak.ShapeAt.derivative_factor`、`ShapeAt.pattern`** 在实际开通区间换回原高度 Q，D 取物理归一化 d=1。D′ 是可微正因子乘 H，H=0 时 D″ 是同一正因子乘 H′。T 是严格下降的正函数，H′=正因子·L·(dR−T)。此处 d=(cr)²，端点 R 仍可有符号。
* **`critical_last_count`、`UpperArc.Peak.OnSpan.classify`、`OnSpan.count`** 对满足上述 Q 导数规律、端点同号判据与切口符号条件的开通区间，D 零点均有固定方向，至多最右端例外。例外零点若非简单则为严格二重极小值，且此前无零点。对任意有限零点集，D 计重至多二。切口符号和实际开通条件仍须在具体参数族上验证。
* **`UpperArc.Peak.Shot.good_increase`、`Region.bracket`、`Region.span`、`Ratios.span`** 靠近上鞍点时，高端实际通行即可推出向内直到固定切口的全程横截开通。证明用两条真实上段入口的单调性和整体慢速度条件。由此在可比尺度上，任意足够小固定切口与实际高端之间，验证端点和切口符号后即可应用 `CriticalLast`，无需较低切口本身闭合。
* **`UpperArc.Center.Coeffs.refine`、`Coeffs.cut`、`Finite.ordinary_cut`** 在任意实际普通切口且 M_ph>0、|δ|≤M_ph 时，若 α(B−Bstar)≥0 且 D′≥0 则 D>0，若 α(B−Bstar)≤0 且 D′≤0 则 D<0。证明把误差在两个中心缺陷方向消去后使用严格行列式不等式，不需先假定切口处 D′ 的极限非零。
* **`UpperArc.Finite.cut_cases`、`Finite.left_cut`、`Finite.right_cut`、`Finite.bounded_cut`** 对 K→−1 的有界慢尺度，若某个更高的固定内点也有实际通行，切口出现慢零点时必有 g>0。左侧零点时，a≥0 蕴含切口导数严格负。右侧零点时实际作用量之差趋于正无穷。结合普通情形，α>0 且小漂移时得到切口符号规则。
* **`UpperArc.Far.cut_slope`、`Finite.far_cut`** 在较大慢尺度 B=L²、h/L→0 下，若 b/L 与 a=α/h 之比收敛，a>0 且 δ/a→0，则实际通行的固定切口上 D′<0，α(B−Bstar)>0。即使 a→0，仍通过对称轴差商获得严格导数方向。未假设 |lim b/L|<2。
* **`UpperArc.Peak.Limit.bounded_comparable`、`Peak.Limit.far_comparable`** 已在物理参数表述中证明有限鞍点 K→−1、h²u→1、h²x→1、0<α、(b/L)/(α/h) 收敛的临界分类，L=h 或 L=√B 且 h/L→0。给定实际高端 u 正规且通行和小漂移条件，x≤u 处的每个 D 零点要么沿既定方向简单穿过，要么是区间至 u 最后一个零点且至多二重。两个固定切口的开通、符号、余项和端点判据都已在证明内导出。尚不含 b 主导分支。
* **`UpperArc.Peak.Dominant.feet`、`Dominant.capacity_ratio`、`Dominant.denominators`** 在 b/L=ρ>0、(α/h)/ρ→0、δ/ρ→0 的反射方向上，入口差为 o(ρ)，同距平移后 yP 两侧之差除以 ρ 趋于 2my²。此式不要求极限速度为正，故也覆盖慢阻点。
* **`UpperArc.Peak.anchor`、`Dominant.anchor_limit`** 在 m=1 的主导支构造并证明存在固定 y>1，使两侧入口平移至 y+o(1) 并保持 o(ρ) 的相对偏移后，实际 J 差除以 ρ 收敛至严格负值。证明在有限作用量中消去公共对数并控制实际漂移误差。
* **`UpperArc.Peak.Shot.cost_deriv`、`Dominant.sweep`、`Dominant.bounded_cost`** 已在 m=1、ρ=b/L 主导支证明实际比较量 G=(J_R−J_L)/ρ 满足 G≤d<0，且对两侧归一化分母 Pᵢ 都有 BG−log Pᵢ≤C，B>0。先从实际通行区间推出整段平移后的通行，再积分 G 和 BG−log(yP_L) 的非负导数。此处 B 是估计常数。
* **`UpperArc.Peak.Dominant.far_limit`、`Dominant.far_critical`、`Dominant.far_cost`** 在 m→0、g=1 主导支，实际通行强制 0≤β≤2。β<2 时 G 趋于 −π/√(4−β²)，包含 β=0。β=2 时未除以 ρ 的作用量差趋于负无穷。因此两侧对数估计同样成立。
* **`UpperArc.Peak.Ratios.transient_ratio`、`Dominant.rising`、`Limit.dominant`** 以 ρ=b/L>0、(α/h)/ρ→0 归一化，余项依次除以 ρ 和正的入口时间后有有限极限。在 D=0 处由两侧对数界得到 P_L P_R>√t，进而原参数下 D′>0。覆盖 L=h 和 L=√B、h/L→0，允许 α 两种符号。此处使用的是实际正规通行、|δ|≤phaseDefect 与 D=0。
* **`UpperArc.Peak.Limit.dominant_signed`、`Limit.dominant_last`** 对两种 b 符号证明 bD′>0。由同一场开放通行区间内的方向一致性，x≤u、h²x→1、h²u→1、D(x)=0 时区间 (x,u] 内无其他零点。
* **`UpperArc.Peak.Limit.classify`、`UpperArc.window_rule`、`UpperArc.window_mass`、`UpperArc.window_tube`** 对任意给定实数 C，存在原球面管 Uρ(H)，对所有充分接近零的同一真实场，满足 |α|√Qmax ≤ C、kQmax ≤ C 的管内周期轨按重数至多三条。包含 kQmax 逼近 −1 的所有相对尺度。利用反射、整段有效域、临界零点方向和计重 Rolle，不要求该窗口本身与鞍点分离。仍须处理无界乘积区，尚非无条件统一上界。
* **`UpperArc.Equator.actual_arc`、`Equator.exact_face`、`Equator.profiles`** 令 W=sY，u=−X/(1+Y)，s 为转折高度的倒数。对于极限 k/h²=1、α/h>−2 的左弧，证明从原场转折点到固定法向截面的完整实轨道段、全段 q>1，投影值为 s 乘联合光滑正因子，且零尺度面精确满足第一积分。反射后同时适用于 |α/h|<2。
* **`UpperArc.Equator.FaceLaw.extend`、`Equator.angular_pos`、`Equator.Profile.slope`** 构造两投影差除以倾斜参数再除以 s 的光滑延拓，利用差商的精确微分方程排除零极限。包含倾斜参数为零时，归一化比值 S₁ 在 s=0 取 1 且对 s 的导数严格为负。
* **`UpperArc.Finite.general_cut`** 只要同一场还有更高的有限尺度真实通行，且慢参数有有限极限，就能在任意较低的有限内点使用有向截面判据。证明包括极限慢多项式内部触零时的二重性和真实作用量发散，无需 k/h² 的符号限制。
* **`UpperArc.Station.near`、`Gates.interior`、`Moving.test`、`Moving.gradient`** 对用任意递减参数描述的真实转折高度，证明两侧投影同增时通行向内延续，且 D 与 D′ 可在固定截面由投影值、对数速度及慢通道权函数计算。公共时钟的正因子在导数比中消去，未赋予时钟额外高阶光滑性。
* **`UpperArc.Equator.open_near`、`Equator.axis_exact`、`Equator.drift_scaled`** 在 k/h²→1、|α/h| 极限小于 2、h²Q→∞ 的区间，真实通行等价于横截通行；证明真实闭合点对每个指定 N 都满足 |δ|≤h^N·phaseDefect。使用实际慢通道在中心族上的正性及真实首返恒等式，不预设通行或漂移估计。
* **高处赤道区间（部分）** `UpperArc.Equator.sign` 在真实有效域内把首返比较函数的物理高度导数写成正因子乘光滑函数 `H`。当 `k=h²` 且极限 `|α/h|<2` 时，`bounded_face`、`large_face` 计算两种尺度下的零尺度面，`central_zero` 与 `central_symmetric` 核验两组中心恒等式。尚未得到整个高处区间的计数结论。
* **赤道区间两中心系数（已核验的中间结果）** `UpperArc.Equator.decompose` 在有界下部尺度且 `|lim α/h|<2` 时，把含漂移的 `H` 化为负因子乘 `A+aG·R(s)`，其中 `R'(s)<0` 在同一场的一整个正向小区间成立。系数在零轴上的取值由 `linear_face`、`mixed_face` 证明，端点斜率由 `ratio_d` 证明。
* **赤道区间真实域（已核验的中间结果）** `UpperArc.Escape.equator_span` 对 `h²Q→∞, k/h²→1, |lim α/h|<2` 仅从高处实际通过推出固定同一场到有限截面的整段开通过。`equator_opens` 证实端点通过与开通过等价，`equator_drift` 给每个固定阶数的闭合漂移估计。
* **赤道有界下部尺度（子情形闭合）** `UpperArc.Escape.equator_bounded` 在 `h²Q→∞, k/h²→1, |lim α/h|<2`，`b/h,B/h²` 收敛时，对真实通过、`α≥0` 和小漂移条件下的每个比较零点证明 `p.signedPhase * deriv (p.D 1) Q < 0`。下部大尺度及其他极限方向另行处理。
* **赤道大尺度可比情形（子情形闭合）** `UpperArc.Escape.equator_comparable` 在 `h/√B→0`，`α>0`，`b/√B` 与 `(b/√B)/(α/h)` 收敛且真实通过、小漂移时推出严格定向。归一化导数的极限系数为 −1，见 `Equator.relative_H`。
* **正系数赤道无实根方向（下部尺度全部闭合）** `UpperArc.Escape.equator_direction` 在 `h²Q→∞, k/h²→1, |lim α/h|<2` 时，不再假定 `b/h,B/h²` 的大小。真实通过、非负倾角、非零相位缺陷及 `|δ|≤phaseDefect` 蕴含比较零点严格定向。外尺度 `|β|<2` 的相对极限见 `Equator.ray_measure`，`β=±2` 的真实作用差发散见 `Equator.outer_critical`。尚需处理双方向、两实方向和零系数角点。
* **定理 2 的无高度限制子区域** 对每个固定 `0≤A<2`，`UpperArc.Wedge.projection` 证明统一管及统一半径内，对全部 `k≥0, |α|≤A√k` 的场，`N(Y,H,ρ)≤n(B,k,α)`。更精确的 `Wedge.tube` 为 `α(B−B⋆)=0` 时至多一重，其余至多二重。通过两侧真实首次返回及原球面管的重数转移，无 Qmax 截断。`Wedge.sharp` 给上述区域任意预设三参数列的同时双曲达界，达界部分也包括 `A=2`。
* **无穷远单根的局部轨道**。在右侧反射后的角向系数 `a < -2` 时，`Pole.large` 选取较大倒数根 `l>1`。`Pole.root`、`Pole.branch` 构造移动平衡点与不变图，`Pole.Branch.rate0` 计算鞍点比 `l²−1`。`Pole.loc_jet`、`Pole.Branch.flight` 证明局部通行是原场在 `q>1` 中的正时间轨道段。此处尚未给出单根方向全域的计数结论。
* **无穷远单根的单侧通行**。`Pole.Branch.profile` 合成真实上转点、入射截面、鞍点通行、出射截面和下方投影。`s=t^J` 时投影足为 `star(p)+t^(J*expo(p))*A(p,t)`，其中 `star` 为 C¹⁰，`A` 为 C⁸ 且在基点为正。`Pole.Branch.triangle` 与 `profile.aligned` 给出三角形中心族上的精确值。尚需配对另一侧并证明导数的方向。
* **正力单根方向的首返导数和漂移**。`Pole.pair` 使两侧真实上弧共用转点与权函数。`Pole.sign` 给出开域上的导数符号分解。`Pole.axis_exact` 在三角形中心参数上给出位移零与邻域恒等式。`Pole.drift_scaled` 对每个固定的 `a>2`、任意阶 `N` 证明根处的相对漂移控制，不要求慢速率有正下界。方向计数仍需消去两个中心偏差。
* **单根方向的单调性和有效域**。`Pole.E₀_face`、`Pole.V₀_face` 计算有界慢尺度面上的仿射限制，`Pole.decompose` 证明在固定同一场的区间上两个偏差系数比严格递减。`Escape.pole_span` 从真实远端通行推出直至固定有限截面的整段开域。
* **定理 2 在远离双根的有界倾角比区间**。`Away.tube`、`Away.projection` 对任意固定 `A≥0` 与 `ε>0`，在 `k≥0`、`|α|≤A√k`、`abs(abs(α)−2√k)≥ε√k` 上给出统一球面管内的完整计重数上界。`Wedge.sharp_any` 不需最后一个条件，对该有界比内任意预设的三参数序列给出同时达界。此结果未覆盖趋于双根的上界、无限倾角比或负 k 角区，不能据此宣称全定理。
* **双根区第一步**　`UpperArc.Double.retraction`、`Retraction.exact_outgoing`、`lens`、`Lens.good`。在 `ref (-2)` 的径向角点 `(t,u)=(0,1)` 附近，构造实际对数径向方程的 C¹⁶ 投影及局部逆，证明极限投影在出射半区是恒等映射（平方偏差除以 t 的单侧最大值原理）。令 `J=√(1−B)`，角度再乘 `J*τ`，投影速度严格为 `J²(w+a/J+k/w)`。只涉及局部坐标变换，尚未从这里得到计数定理。
* **双根区的通行判据与真轨道**　`UpperArc.Double.factors`、`Good.iff_pos`、`sector`、`Sector.fly`。用参数图构造 C¹⁶ 权重 B，证明 `D ∂w B = −B`，在全闭区间上 B 为正当且仅当从固定入射前角度到目标角度的 D 处处为正。通过第一停点后的最大值论证排除虚假延拓。当 `s*gain(p,s)=t*B(p,w)`、s、t 正且目标在指定小盒子内时，原场从对应上转点沿 `q>1` 真轨道到该点。尚需出射截面、比较分解与全区间覆盖。
* **双根区前段的截面**　`Double.Sector.timing` 用入射反函数从同一个通行量恢复原高度。`Sector.landing` 从固定正径向截面延续到水平截面，在双根极限证明足点为 1、对 `1−w` 的导数严格为正。`Sector.Landing.patch`、`Patch.near` 给出通行量为正时两条实轨道对应的门、同钟速率和对数导数，包含反射的原场。尚未得到贯穿双根区的比较结论。
* **双根前段中心与比较**　`Double.Patch.sign`、`Sector.Landing.shape`、`Shape.monotone` 证明比较式与真导数正比，两个偏差系数的比值随坐标严格下降。`Sector.Landing.shared`、`Sector.Landing.admission` 从角速度的全区间正性和两侧尾函数的连续性，证明前段在中心的真实通行，无需双根分离假设。上界仍须接入归一化偏差、闭轨漂移和两段覆盖。
* **双根区漂移估计**　`Double.Patch.project_live`、`composition`、`relative` 在物理变量中证明，保持归一化角参数不变的中心投影保留正通行量，真闭轨的漂移绝对值小于等于 `(c*m)^N * phaseDefect`。这套估计适用于已验证中心通行和同角域的截面，包括前段，无需下部系数有界。
* **双根前段比较。** `Double.Test.vanishing` 在物理有效域内以同一场的真实首返消去中心常数项，`Double.Test.oriented` 给出校正后的单调系数比，`Double.front` 实现前段。尚缺跨段拼接和后段。
* **双根局部区间。** `Double.Test.span` 对同一扰动和同一上转高度给出整段通行、闭合时任意阶漂移估计及有界与大尺度的导数符号传递。此处仍限制在有效的单张局部坐标内。
* **双根前段的覆盖。** `Sector.Timing.endpoint`、`Sector.Landing.connect` 把原上转高度与有效的前段及任意充分小的固定截面精确配对。 `Double.subdivision` 给出紧区间上的统一细分。后段需另证。
* **双根后段的飞行。** `Double.After.boundary`、`After.reference`、`After.flight`、`After.curve_d` 以终点角度的倒数为参数，证明从双根区域的变动出口到任一中间截面的上部轨迹及其极限，另有参数光滑依赖。
* **后段标签和横截。** `After.projected` 用水平场沿同一条极限轨迹的守恒量读出投影标签。`After.strips` 与 `After.cuts` 对包含零端点的倒数区间选用统一有效域，并证明指定小正截面的存在与横截。
* **双根后段的真实截面。** `After.Cut.profile` 将后段标签严格分解为倒数参数乘以光滑正因子。`After.Profile.patch` 接回共用的进入时钟。`After.discriminant`、`After.axis_gap` 和 `After.Profile.admission` 用角向有效域和精确中心恒等式推出两侧通行。
* **双根后段除法。** `After.Profile.edge` 在倒数参数零处证明分子对每个场精确消失。`form_c` 得到七阶光滑的商。`After.Profile.test` 给出完整后段局部比较，斜率函数为 2 减去倒数参数，导数为 −1。
* **双根整个远端。** `After.chain`、`After.cover` 与 `Double.whole` 将任意逃逸上转高度连至每个充分小的固定倒数截面，含接缝值等于零的单边情形。每一段的首返均属同一扰动。
* **定理 2，任意固定正扇区（含双根）。** `UpperArc.Escape.positive_rule` 对比例 k/h²→1、α/h→a 的任意有限实数 a 处理逃逸高度，含 a=±2。`UpperArc.Wedge.full` 在每个固定 A≥0、k≥0、|α|≤A√k 的扇区联合证明统一球面管中按真实首次返回消失阶求和的分片上界，以及任意给定三参数序列的达界。没有高度限制。全参数结论仍缺 k/α²→0 的鞍点至无穷远过渡区及其他未闭合分支。
* **三重上界的剩余情形** `UpperArc.Corner.select` 严格证明正则高转向点的三种备选。`UpperArc.Corner.upper` 把十二维原场的 `UniformUpper` 化为两个显式的待证命题 `Corner.Drift`、`Corner.Direction`。二者只涉及 α>0、k/α²→0、α²Q→∞ 的真实射击与临界零点，当前是归约，定理 1 未闭合。
* **穿越角区的局部方程** `UpperArc.Corner.frame`、`Frame.law` 证明（centralnf）及逆映射。`Graph.base_curve` 在极限正侧给出精确不变图，`End.speed` 分解为 t(t−τ)j，`read_jet` 给出原场的时间倍数。这组结果不要求预先给定不变图。
* **角区中段** `UpperArc.Corner.factor` 构造光滑积分因子并在移动端点两侧验证微分式。`Ready.entrance` 与 `Ready.decreasing` 证明入口标记覆盖整段正则转向线且真实转向高度导数严格为负。`Ready.actual` 连接同一转向点与两侧截面，时间变换后在原场上全程 q>1。尚需把截面连至底部首返并完成方向判别。
* **右出口** `Corner.Graph.uniform` 证明不变图在中心参数族上与右侧指定不变直线相合，含移动端点。`Corner.Frame.Right.landings` 给出真实右侧通道上的投影、光滑性、极限值 1、严格正的横向导数及中心族精确取值。
* **左出口** `Corner.Left.Start.flight`、`Left.label_eq`、`Left.Cut.profile` 把负动量入口延伸至固定法向截面，建立正的光滑因子 `L=wU`。投影有效性沿整条极限边成立，允许左截面高度发散。若入口在不变线上则投影精确。
* **角区两端** `Corner.Left.Profile.identity` 用平方误差除以径向距离的单调性证明真实鞍点入纤维与不变线重合。`Corner.pairs` 构造同一对截面，`Pair.gates` 给出同一真实转点的左右轨道及高度导数为负，`Pair.cover` 覆盖趋于该端点的每个正则转点。这里尚未调用下部通行条件。
* **角区真实位移** `Corner.sectors` 对任意阶数构造截面。`Pair.l_motion`、`r_motion`、`nearby` 在开支上对同一高度和时钟求导。`Pair.power`、`split` 将真实位移拆成漂移与高次余项，尚需验证余项在中心上消失。
* **已闭合角区漂移** `Corner.Pair.admitted` 在精确中心上排除沿途停点，`Pair.central` 验证两半首返相等。`End.rule` 将可行条件化为固定 `w W(p,0) > max(0,-K)`，`Pair.composition` 因而可沿中心投影作差。`Escape.corner_drift` 对任意固定自然数 N 和 `a → 1, K → 0, h²Q → ∞` 的真实闭合转点给出 `|δ| ≤ h^N phaseDefect`。`Corner.drift` 无前提闭合 `Corner.upper` 的第一项。剩余统一上界节点是 `Corner.Direction`。
* **角区计重数的导数判别** `Corner.Span.classify`、`Span.rising` 保留二阶导数及终点零点次序。`Moving.gradient_identity`、`Ready.level_c`、`Pair.track` 把原场 `D 1` 关于实际高度的导数写成正可微因子乘截面分子。判别所需的符号与单调性尚需由分子推出。
* **角点下半场系数占优情形已证。** `Corner.Pair.decompose` 和 `flat` 给出精确分解与端点平坦性，`Pair.covered`、`Band.open_interval` 把同场的开首返区间接到入口坐标；`UpperArc.Escape.corner_outer` 证明下半场尺度占优时临界点的末零规则。有限比值另需证明。
* **角点有限比值的归约已证。** `Escape.corner_cuts` 无条件给出固定内截面通行，`Corner.Pair.call` 将该截面的 `Prefix` 接到任意指定外端点。`Corner.direction` 把余下任务明确归结到 `Pair.Bounded`，该局部导数判别仍待证，尚未据此认定统一上界。
* **角点中心除法已证。** `Corner.Pair.ρ_axis`、`edge_zero` 与 `H₁_axis` 使用真实通行和首返恒等式消去三个余项。`Pair.solve` 取沿每一场固定的系数，`Pair.split_H` 给出与论文式 (signcorner) 对应的精确分解因子，包含两条偏差轴。
* **角点导数判别的微分部分已证。** `Pair.canonical` 给出精确分子式，`rises`、`F₁_d` 与 `compare_test` 保证严格单调性和双重接触处的导数变换。`Corner.by_signs` 把余项缩减为三个局部符号不等式。
* **定理 1 完整声明已证。** `Corner.Pair.edge_expansion` 与 `left_bound` 给出移动端点换号时的左截面上界，进而闭合 `UpperArc.Corner.full_direction`。`CrossZero.uniform_upper` 无关于解析估计的附加条件。`CrossZero.theorem1` 和 `theorem1_sequence` 同时覆盖十二系数场的计重数上界、固定 x² 系数的实现及固定基点等式。该节点构建与全库公理检查通过，758 个模块 11,089 项声明仅用 `propext`、`Classical.choice`、`Quot.sound`。
* **定理 3 端点作用量已证。** `Transition.fixed` 在原向量场验证仅 B 改变。`Transition.action_gap` 用精确原函数和有理指数下界证明（Iineq）严格不等式。`Transition.rightAction_deriv` 在共同正下界下逐点微分并控制积分，得到右作用量在 g=0 的导数严格为负。实际鞍环和折叠仍需证明。
* **定理 3 位移延拓和参数横截已证。** `Transition.Setup.live` 证明每个充分小的正尺度、正距离下两侧真实首返开放，且 `F` 与同一场的真实射击位移相等。漂移分解 `coefficient` 和无漂移的精确对数恒等式 `logs` 推出 `less`，即固定漂移、固定与移动鞍点的幂坐标距离时，δ≥0 且 F≤0 蕴含 F_g<0，含端点。还需证明实际出生和折叠。
* **定理 3 固定漂移已证。** `Transition.Setup.Box.slabs` 可先固定充分小的上端截面 s，再取小参数半宽 e，最后取小 r。`Slab.choose` 构造单个 δ∈(0,r²)，在 g=0 时端点为负、某一内点为正，`Fixed.before`、`below`、`after` 分别控制 g=−e 端点、全区间的截面值与 g=e 全段。`Slab.rises` 给真实端点向内的严格递增段。尚缺轨道层的出生和折叠。
* **定理 3 参数分界与内部通行已证。** `Fixed.thresholds` 给出 i<0<j 两处分界，i 为端点相等，j 在内部达到最大值零。`Transition.uniform_finite`、`uniform_band` 分别处理所有有限高转点和固定内带的无界高度。`Transition.counts_near` 对任意有限闭合转点集给出全段至多三重、内段至多两重，尚未据此报告轨道出生或非退化折叠。
* **定理 3 的真实首返非退化折叠已证。** `Transition.Setup.routes` 给出一族固定扰动与一负一正两个阈值。`Route.inner`、`two`、`mid_single`、`last_single`、`fold`、`after_fold` 在高转点区间分类全部根。`Route.nondegenerate_fold` 在固定底截面构造真实首返，证明原场的二重极限环及位移的二阶空间导数非零、沿原参数 B 的一阶导数严格负。`lake build` 与 `lake env lean Audit.lean` 通过，794 模块内 11580 条声明的传递公理并集为三项标准公理。
* **定理 3 的全程追踪及汇合。** `Transition.Setup.tubes`、`Transition.Setup.Tube.diagram` 给出原 B 区间，`Diagram.exactly` 按高度穷尽固定球面管内所有周期像，`Tracks` 给出实际轨道的 Hausdorff 连续性与最大高度光滑性。两外环同时趋于同一个二重环，`Diagram.left_count/centre_count/fold_count/right_count` 按原场首返重数得到 2、3、3、1。出生处 `Route.birth_limit` 证明新环上转点达到鞍点高度的极限。尚缺整环的同宿极限。803 模块、11693 条声明的传递公理并集为三项标准公理。
* **定理 3 的真实半轨。** `Saddle.reclock_image` 补证换时后两端及整个像相等。`Transition.past_clock` 在时标有正下界时保留负半轴。`UpperArc.Peak.Frame.AxisSafe.past` 用出射轴上的指数运动和闭段上的正下界，在原二次场和原时间下从上鞍点出发。`saddle_near` 直接计算雅可比行列式并证明 q≥4 区域平衡点唯一。
* **定理 3 的整环极限。** `Frame.passage_of_flight`、`AxisSafe.compare` 控制真实入射段的两个坐标，得到双向逼近。`Peak.Shot.follows` 把极限出口实际续到底截面。`Transition.Setup.prepared` 验证全段两侧的通行条件和同一鞍点。`Route.birth_orbit` 从同批闭轨的两首达点极限相等得到同宿环。真实解在整条实轴上单射，正反两端趋向同一鞍点；加上鞍点的紧致像不计作周期轨。
* **定理 3 完整声明。** `Transition.realizations`、`CrossZero.theorem3` 在固定原球面管内给出一列 k=−h²、α=h、b=−11h/10、δ>0 的固定扰动和原 B 的两个分界。`Scenario` 继承 `Diagram` 中全部真实轨道追踪和折叠性质，另有出生极限和鞍环本身到 H 的一致距离界。各条周期轨到 H 的距离由同一个趋零的 ξ 控制。总入口及公理审计通过，823 模块 11862 条声明仅用三项标准公理。

### 定理 2 的全参数上界

* `OnSpan.directed_nonpos` 在有界慢尺度保留非正相位时严格定向的结论。另一种尺度由 `Dominant.ends` 从真实比较零点的对数平衡推出两侧端点严格为正，再由 `Limit.ends_above` 恢复原场 B>B⋆，包括倾斜为零的情况。反射前后保留 b 与导数的乘积符号。见 [PeakEndSign.lean](CrossZero/PeakEndSign.lean)、[PeakEndPhysical.lean](CrossZero/PeakEndPhysical.lean) 和 [ProjectionWindow.lean](CrossZero/ProjectionWindow.lean)。
* `Corner.Pair.initial_zoom` 从中心图的不变性及正衰减率证明 G(0)<0 当且仅当 k<k∞。在三环区外，正相位给出 G(0)≥0，比较函数在正时间严格增加。由此 `Corner.directed` 覆盖 k/α² 趋零、α²Q 趋无穷的剩余区域。见 [ProjectionThreshold.lean](CrossZero/ProjectionThreshold.lean)、[ProjectionStart.lean](CrossZero/ProjectionStart.lean)、[ProjectionTest.lean](CrossZero/ProjectionTest.lean) 和 [ProjectionEscape.lean](CrossZero/ProjectionEscape.lean)。
* `Projection.rule` 与 `Projection.mass` 在 n<3 时使所有相关 D 零点简单且导数同号，n=1 时排除这些零点。原场高转点的计重数 Rolle 定理与球面管捕获给出 `CrossZero.projection_upper`。n=3 沿用定理 1 的估计。

### 定理 2 的全参数达界

* [TripleInterval.lean](CrossZero/TripleInterval.lean) 的 `Mixed.tests`、`Tests.late` 给出固定高截面的符号。在前两行、α>0 时，`Realization.trial` 保持 B、k、α，先固定 b，再沿闭区间改变 δ。`no_late_root` 对区间两端排除任意高的闭合转点。
* [TripleEndpoint.lean](CrossZero/TripleEndpoint.lean) 以原场间隙 B−B⋆ 为分母取相对极限。有限鞍点及无穷远的入口速度由此保持正性。即使极限二次式在入口为零，[TripleFree.lean](CrossZero/TripleFree.lean) 也以正斜率控制邻域，再接到整条向外半轴。`peak_open`、`escape_open`、`high_open` 得到原场所有足够高正则转点的双侧实际通行。
* [TriplePulse.lean](CrossZero/TriplePulse.lean) 从对数导数的严格估计得到每个固定场末端的符号。鞍点的两幂指数差除以归一化倾斜量有严格正极限。无穷远侧保留完整的 t(t−τ) 时钟，并从中提出 t−max(0,τ)，允许 k=0。`corner_sign` 在零端点使用 k<k∞，在正端点使用左侧速率消失。`peak_rising`、`corner_rising` 把附近参数的所有更高正则转点纳入同一坐标图，合成 [TripleLate.lean](CrossZero/TripleLate.lean) 的 `Realization.late`。
* [TripleOverlap.lean](CrossZero/TripleOverlap.lean) 用连通性证明两个开条件有交点。该场在更高处先有正值，再有负值及严格递减段。连同前两次测试，[TripleSimple.lean](CrossZero/TripleSimple.lean) 的 `four_signs` 给出三个不同的闭合转点，计重数上界迫使它们全为单根。反射并反转时间处理 α<0，`Params.realizes_of_simple` 给出真实双曲轨道。合并其他三行后，`CrossZero.theorem2` 无外加假设。总入口和公理审计通过，863 个模块的 12177 条声明仅用三项标准公理。

### 定理 25 的两种精确半径

* [RadiusChart.lean](CrossZero/RadiusChart.lean)、[RadiusInverse.lean](CrossZero/RadiusInverse.lean) 在十二个系数上构造解析坐标。实际仿射共轭、时间缩放的正性和原球面的统一误差见 [RadiusAffine.lean](CrossZero/RadiusAffine.lean)。`Radius.necessary` 将定理 2 变成计重数达到三所必需的严格不等式。
* [RadiusPolynomial.lean](CrossZero/RadiusPolynomial.lean) 的 `sep_sym` 给出分界函数在反射对称场上的精确限制 Ψ。[RadiusNormal.lean](CrossZero/RadiusNormal.lean) 验证沿所有十二个系数的微分。[RadiusComparison.lean](CrossZero/RadiusComparison.lean) 用二阶余项界证明在整个非负侧的严格距离比较。
* [RadiusStationary.lean](CrossZero/RadiusStationary.lean) 与 [RadiusFree.lean](CrossZero/RadiusFree.lean) 分别解两个七维解析方程组。[RadiusScalar.lean](CrossZero/RadiusScalar.lean) 由 Ψ 恒等式求导核对原文的标量方程及近零唯一性。五维平方距离显式取欧氏平方和。
* [RadiusApproach.lean](CrossZero/RadiusApproach.lean) 的 `boundary_sharp` 固定 B 并从小于临界值的一侧逼近 k。沿固定对角变换拉回，第一分量的原 x² 系数恰为 tB，见 `pull_p20`。[RadiusClosure.lean](CrossZero/RadiusClosure.lean) 由此得到对称边界场的任意同截面三双曲环逼近，控制每条轨道在原球面上的双向距离。`Radius.exact_radii` 同时证明两个闭包的最近点和闭球计数，允许任意充分小的固定管宽，e 的上限不依赖 D。
* [RadiusJets.lean](CrossZero/RadiusJets.lean) 核验两组三次多项式代入七个方程后的精确四阶因子分解。[RadiusResidual.lean](CrossZero/RadiusResidual.lean) 和 [RadiusRoots.lean](CrossZero/RadiusRoots.lean) 通过局部逆的 Lipschitz 界和平方差，得到论文的两条带余项的展开。`CrossZero.theorem25` 无外加假设。总入口和公理审计通过，891 个模块的 12711 条声明仅用三项标准公理。

### 定理 4 的三条下界

* [DistanceFamily.lean](CrossZero/DistanceFamily.lean) 用三个不同的原场极限环和趋于 H 的条件定义任意滤子上的族，允许非双曲环。系数下界由精确半径给出。对归一化后三个环的最高转点 Q，`Family.leaves` 由计重数的预算排除任何有界的内部高度区间。
* [DistanceTrade.lean](CrossZero/DistanceTrade.lean) 中 `Distance.lower_bounds` 的三项均取扩展实数下极限。用 h=max(√(−k),α/2) 定标，在真实上升半轨 q=c/h 处比较两条仿射直线，控制 hx。系数距离除以 D 趋于 r<1 时，系数位移除以 D 的任意聚点 v 满足 v.p20+v.p02≥1 及 ‖v‖=r，且 h/√D 趋于 √v.p02。恢复原坐标后，在最高点及斜向点分别作球面最短距离比较。r=1 的折衷下界为零，线性尺度上的下界仍为 1。

### 定理 4 的固定三角形构造

* [TriangleFactor.lean](CrossZero/TriangleFactor.lean) 和 [TriangleCancel.lean](CrossZero/TriangleCancel.lean) 给出与论文尾部展开不同的一条积分证明。固定归一化上鞍点高度 U，令 d=−2B，g=2−(U−2)d。把势能多项式乘以 −d 后写成斜边因子 (1−q/U)² 与 g 乘一个正函数之和。对首变分作势能换元，可精确消掉一个在两个积分端点取相同值的原函数，余项有公因子 g。这个等式也适用于鞍点能量。
* [TriangleLog.lean](CrossZero/TriangleLog.lean) 用上端区间给出除去 g 后的对数下界。[TriangleInverse.lean](CrossZero/TriangleInverse.lean) 在下端区间 [t⁴,2t⁴] 给逆矩下界 1/(8t³)，其中 t=1−Q/U。[TriangleSigns.lean](CrossZero/TriangleSigns.lean) 先固定有限转点，再减小 g，最后只调整共同漂移。四个严格符号对应同一首变分，可将测试点都放在任意指定的 M 与 U 之间（1024≤M<U）。
* [TriangleLevels.lean](CrossZero/TriangleLevels.lean) 与 [TriangleConvergence.lean](CrossZero/TriangleConvergence.lean) 把真实参考卵形线识别为紧矩形中的完整零水平集，并从底边、斜边和顶点向内部移动，验证双向 Hausdorff 收敛。`Power.Upper.Triangle.three` 使用实际首返和同一场的简单根。`Distance.fixed_triangle` 将它拉回论文的 Z_D 及三条原直线，见 [DistanceEdges.lean](CrossZero/DistanceEdges.lean)。
* [DistanceMeridian.lean](CrossZero/DistanceMeridian.lean)、[DistanceRays.lean](CrossZero/DistanceRays.lean) 和 [DistanceMatch.lean](CrossZero/DistanceMatch.lean) 证明每条射线交点的唯一性、大圆距离公式和两边界的双向配对估计。v=1 时上界恰为 D。
* [DistanceSelect.lean](CrossZero/DistanceSelect.lean) 保持相同的三条双曲环，在 Z_{vD} 的 D² 邻域内同时控制两种距离。v=(1+√(2r²−1))/2，原十二个系数的欧氏范数给出 ‖Z_{vD}−X_{−D}‖=rD 的精确恒等式。`Distance.attain` 由上下夹逼给出三个极限。总声明 [CrossZero.theorem4](CrossZero/TheoremFour.lean) 的下界对任意滤子成立，构造对每个充分小的正 D 定义。

### 定理 21

* [CuspFlight.lean](CrossZero/CuspFlight.lean) 将 FourCycles 的解析流沿首达段与同一场真实首次通行比较，通过横截性得到联合实解析。取 Q 为高度坐标，固定 d=1。任意比例见 `Cusp.Triple.scaled`。[CuspHigh.lean](CrossZero/CuspHigh.lean) 的 `Cusp.high_multiplicity` 已证每个充分近零的 n=3 切片内，充分高且满足三个方程的环是重数恰为 3 的真实极限环。
* [CuspScales.lean](CrossZero/CuspScales.lean) 排除有限内部，给出负 k 有限上鞍点及无穷高角区两个端点。[CuspAperture.lean](CrossZero/CuspAperture.lean) 证明充分小且高的正向解满足 |b|、|δ|、1/Q 均小于三参数范数的四次方根。另一个方向由翻转得到。
* [CuspGoal.lean](CrossZero/CuspGoal.lean) 的 `Cusp.assemble` 是归约。所需输入见 [CuspBox.lean](CrossZero/CuspBox.lean) 中的 `RankedHigh`、`ClosedHigh`、`AnchorCount`，分别对应横向参数秩、倒数高度闭包上的边界排除、参考切片解数。这三条均未作为公理使用。[CuspConnected.lean](CrossZero/CuspConnected.lean) 在正向切片逐坐标连通延拓。[CuspCycle.lean](CrossZero/CuspCycle.lean) 用同一场三个互异双曲极限环的球面 Hausdorff 距离表述任意近分裂。

### 定理 21 的非奇异性

* [CuspCoercive.lean](CrossZero/CuspCoercive.lean) 的 `Cusp.coercive` 微分真正水平段的作用量，计入出入口及足点运动。用初速度与底部尺度加权后，导数有正下界。允许入口足点趋零及任意接近停止。[CuspBalance.lean](CrossZero/CuspBalance.lean) 将相反方向的两段合并。
* [CuspClosing.lean](CrossZero/CuspClosing.lean) 与 [CuspTangent.lean](CrossZero/CuspTangent.lean) 构造使闭合位移的一阶变化为零的方向。参数变化只涉及 b 和 δ，固定图中时间坐标。沿该方向的整个对数比导数严格为负。实际高度可以移动，[CuspCoordinates.lean](CrossZero/CuspCoordinates.lean) 将导数换回原坐标。
* [CuspPeakBound.lean](CrossZero/CuspPeakBound.lean) 利用真实驻点方程及不对称量和时间两次除法，证明有限鞍点处对数项乘以两个入口权重的较小者及慢尺度平方后趋零。[CuspPeakRank.lean](CrossZero/CuspPeakRank.lean) 将此应用于所有有限鞍点情形。
* [CuspLinearRate.lean](CrossZero/CuspLinearRate.lean) 证明无穷远角区的时钟一次项在 b 和 δ 方向不变。由混合导数交换和显式原函数比较得到 [CuspAttenuation.lean](CrossZero/CuspAttenuation.lean) 中的加权对数导数界。[CuspCornerWidth.lean](CrossZero/CuspCornerWidth.lean) 用真实驻点方程给出到移动鞍点的距离下界。[CuspCornerHeight.lean](CrossZero/CuspCornerHeight.lean) 验证转点在真实开域上的联合微分。[CuspCornerRank.lean](CrossZero/CuspCornerRank.lean) 覆盖角区所有三重根。
* `Cusp.ranked_high` 无条件闭合 `RankedHigh`。结合高度二阶导数严格为正，`Cusp.full_rank` 给出正方向整个小邻域内的非奇异性。总入口与公理审计通过，992 个本地模块的 13902 条声明仅用三项标准公理。

### 定理 21 的闭包边界

* [CuspNesting.lean](CrossZero/CuspNesting.lean) 先在每个正向三环基点取内极限，再让这些基点趋于原点。保留高度的倒数坐标。[CuspFixed.lean](CrossZero/CuspFixed.lean) 证明内极限的两个归一化尺度仍严格正。给定基点可任意接近分界面。
* [CuspProbe.lean](CrossZero/CuspProbe.lean) 对放大的左右首返导数交叉作差，在通行停止处也连续。[CuspPassLimit.lean](CrossZero/CuspPassLimit.lean) 证明极限时只要一侧开通且交叉差为零，两侧都开通，并且内点三重性保留。在稍低的固定转点则传递非负号。[CuspLogWall.lean](CrossZero/CuspLogWall.lean) 排除在端点的右邻域内非负而导数又有正的对数型下界的情况。
* [CuspPeakStop.lean](CrossZero/CuspPeakStop.lean) 从幂指数差和驻点方程证明有限上鞍点处左入口必停。[CuspCenters.lean](CrossZero/CuspCenters.lean) 由严格有符号间隙证明至少一侧入口正。[CuspPeakWall.lean](CrossZero/CuspPeakWall.lean) 在真实开段上验证导数下界。`Cusp.Nest.peak` 由此排除有限鞍点处的边界。
* [CuspCornerEdge.lean](CrossZero/CuspCornerEdge.lean) 在零端点用 k<k∞ 排除驻点积聚，在正端点推出左入口停止。[CuspCornerPositive.lean](CrossZero/CuspCornerPositive.lean) 以移动端点的精确展开证明右入口正。[CuspCornerSlope.lean](CrossZero/CuspCornerSlope.lean) 分别提出时钟、左速率和分子中的距离因子。[CuspCornerWall.lean](CrossZero/CuspCornerWall.lean) 验证相应导数下界。合并两种端点后，`Cusp.closed_high` 无条件闭合 `ClosedHigh`。总入口与公理审计通过，1020 个本地模块中 14185 条声明的传递公理并集为三项标准公理。

### 定理 21 的参考路径计数

* 取 (B,k,α)=(0,−h²,h)，h>0。令 β=b/h，t 为上转点距鞍点高度差缩放后取 J 次方根的坐标。[AnchorBracket.lean](CrossZero/AnchorBracket.lean) 给出作用量差严格递减的区间和两端严格异号。由真实底部通行得到 [AnchorInterior.lean](CrossZero/AnchorInterior.lean) 的两侧严格余量。若一侧停止，就在同一场的稍低转点应用先前的符号定理。
* [AnchorTerms.lean](CrossZero/AnchorTerms.lean) 将驻点方程的分子写成两个正系数项之差。[AnchorWindow.lean](CrossZero/AnchorWindow.lean) 证明每个候选三重根都在 h³ 和 h^(1/n) 之间，整数 n 大于极限幂指数。这给出对数项所需的统一控制。
* [AnchorGraph.lean](CrossZero/AnchorGraph.lean) 先由闭轨方程解出 δ。[AnchorRectangle.lean](CrossZero/AnchorRectangle.lean) 给出 (t,β) 矩形四条边上的符号。[AnchorDerivative.lean](CrossZero/AnchorDerivative.lean) 在固定 t 的闭轨图上证明 D 关于 β 的导数严格负，得到 [AnchorCurve.lean](CrossZero/AnchorCurve.lean) 的唯一曲线。
* [AnchorVelocity.lean](CrossZero/AnchorVelocity.lean) 利用物理三方程的满秩性，证明三重根处沿 f=D=0 的曲线有 b′=δ′=0。[AnchorDescent.lean](CrossZero/AnchorDescent.lean) 于是得到 Q′<0，再由 D 的高度二阶导数为正推出驻点处的严格下降。[AnchorRoot.lean](CrossZero/AnchorRoot.lean) 给出矩形内的唯一解。
* [AnchorCapture.lean](CrossZero/AnchorCapture.lean) 从固定邻域内任意三重解出发，用高度和尺度的先验界还原同一个矩形与同一个闭轨图。[TheoremTwentyOne.lean](CrossZero/TheoremTwentyOne.lean) 的 `Cusp.anchor_count` 合并存在性和排他性，`theorem21` 同时调用 `Cusp.ranked_high` 与 `Cusp.closed_high`。至此六条主定理均有无条件证明。此阶段总入口的 1046 个本地模块中 14451 条声明的公理并集为 propext、Classical.choice、Quot.sound。
