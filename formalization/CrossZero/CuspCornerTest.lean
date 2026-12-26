module

public import CrossZero.CuspCornerHeight

@[expose] public section

/-! Combine the moving endpoint estimate and the two true lower
passages in the chart with one vanishing foot. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

lemma corner_join (h : Pair W c v) : Joined W c v 1 0 h.L (cornerR h) := by
  have hr : ContDiffAt ℝ 1 h.R (UpperArc.swap (atLimit (-1) 0,0)) := by
    rw [swap_limit,neg_neg];exact h.R_c.of_le (by norm_num)
  have hp : cornerR h (atLimit (-1) 0,0) = 1 := by
    rw [cornerR,swap_limit,neg_neg];exact h.R0
  exact ⟨h.left,h.right,h.L_c.of_le (by norm_num),
    hr.comp _ (f := UpperArc.swap) swap_c.contDiffAt,(h.L0 _).ge,hp.trans_ge zero_le_one⟩

lemma corner_pass (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), h.valid z → Passage b c h.L (cornerR h) z := by
  filter_upwards [(Pair.zoom_t hd hk ha).eventually h.gates] with z hg hz
  have hr := hz.1.1
  have hm : 0 < z.2.1.m := pos_of_mul_pos_right hz.1.2.1 hr.le
  have he := (hg hz.1.2).1
  have hu := hz.2.passes
  rw [← actual_zoom] at hu
  obtain ⟨hl,hj⟩ := he.domain.mp hu
  refine ⟨⟨hr,hm,he.left.sign,?_⟩,⟨hr,hm,?_,?_⟩⟩
  · rw [largeEntry_eq];exact hl
  · change 0 < cornerR h (zoom (revZ z))
    rw [revZ_zoom,cornerR_swap];exact he.right.sign
  rw [largeEntry_eq]
  change allowed b c (zoom (revZ z)).1
    ((zoom (revZ z)).1.m*cornerR h (zoom (revZ z))) 1
  rw [revZ_zoom,cornerR_swap]
  exact hj

lemma corner_tiny (h : Pair W c v) (hz : Tendsto Z F (𝓝 (0,p,0)))
    (hx : Tendsto (zoom ∘ Z) F (𝓝 tip))
    (hs : ∀ᶠ i in F, Stationary h (Z i)) (ht : Tendsto T F (𝓝 0)) :
    Tiny W c v h.L (cornerR h) (cornerU h) Z T F := by
  obtain ⟨C,hC,hb⟩ := weighted_slope h
  let u (i : ι) := deriv (cornerU h ∘ slide (zoom (Z i)) (T i)) 0
  refine ⟨u,?_,?_⟩
  · filter_upwards [hx.eventually (cornerU_slope h),hs] with i hi hh
    exact (hi hh.valid.1.2.2 (T i)).differentiableAt.hasDerivAt
  have h₀ := hz.fst_nhds.mul_const (4*C)
  rw [zero_mul] at h₀
  apply squeeze_zero_norm' _ h₀
  filter_upwards [hs,(ht.prodMk_nhds hx).eventually hb] with i hi hj
  have he : |distanceTo h (zoom (Z i))*u i| ≤ C := hj hi.valid.1.2.2
  obtain ⟨hm,hp⟩ := hi.weak
  have hr := hi.valid.1.1
  have hd : 0 < scaleD c (Z i) := pow_pos (mul_pos h.scale hr) _
  rw [abs_mul,abs_of_pos hi.distance] at he
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hr hm),abs_mul,abs_of_pos hd,
    ← mul_assoc, mul_assoc (Z i).1, mul_assoc (Z i).1]
  apply mul_le_mul_of_nonneg_left _ hr.le
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left he (by norm_num))

lemma corner_estimate (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1)
    (hz : Tendsto Z F (𝓝 (0,p,0))) (hs : ∀ᶠ i in F, Stationary h (Z i)) :
    Estimate W c v h.L (cornerR h) (cornerU h) F Z := by
  have hf : ContDiffAt ℝ 1 h.f.U (atLimit p.a p.k,0) := by
    rw [ha,hk];exact h.f.smooth.of_le (by norm_num)
  have hp : 0 < h.f.U (atLimit p.a p.k,0) := by rw [ha,hk];exact h.f.positive
  have hg : ContDiffAt ℝ 1 (cornerR h) (atLimit p.flip.a p.flip.k,0) := by
    rw [Settings.flip_a,Settings.flip_k,ha,hk];exact (corner_join h).R'
  have hq : 0 < cornerR h (atLimit p.flip.a p.flip.k,0) := by
    rw [Settings.flip_a,Settings.flip_k,ha,hk,cornerR,swap_limit,neg_neg];exact h.R0.trans_gt one_pos
  refine ⟨?_,fun _ ht => linear_rel hd hz ht hf hp (Eventually.of_forall fun _ => rfl)
    (hs.mono fun i hi => h.live_pos (x := zoom (Z i)) hi.valid.1.2),
    fun _ ht => pos_rel (by simp [hd]) (rev_lim hz) ht hg hq,
    fun _ ht => corner_tiny h hz ((Pair.zoom_t hd hk ha).comp hz) hs ht⟩
  filter_upwards [hz.eventually (corner_pass h hd hk ha),hs] with i hi hh
  exact hi hh.valid

end CrossZero.Cusp
