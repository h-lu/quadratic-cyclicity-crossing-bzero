module

public import CrossZero.EquatorSection

@[expose] public section

/-! The same small positive normal level can be used on both arcs.
In the reciprocal angular coordinate the cut is regular even at zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}
variable {n : ℕ} {K : Set BasePoint} {b : Chart K n} {v M : ℝ}

def axis (b : Chart K n) (c a r : ℝ) := r*Real.exp (b.tau (edge c a r))

lemma axis_c (b : Chart K n) (c a : ℝ) : ContDiff ℝ 1 (axis b c a) :=
  contDiff_id.mul (((b.tau_c.of_le (by simp)).comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).exp)

lemma axis_pos (b : Chart K n) (c a : ℝ) : 0 < deriv (axis b c a) 0 := by
  have ht : DifferentiableAt ℝ (fun r => Real.exp (b.tau (edge c a r))) 0 :=
    ((b.tau_c.differentiable (by simp)).differentiableAt.comp _ (f := edge c a)
      (by unfold edge;fun_prop)).exp
  have he := ((hasDerivAt_id' (0:ℝ)).mul ht.hasDerivAt).deriv
  exact he.trans_gt (by simpa using Real.exp_pos (b.tau (edge c a 0)))

lemma normal_tip (b : Chart K n) (c : ℝ) (ha : -2 < a) (hu : 0 < u) :
    normal b c (tip a,u) = axis b c a (1/u) := by
  rw [normal,state_tip _ ha hu,Chart.rect_eq]
  change (1/u-Horizontal.graph b.A (c,atFoot (atLimit a 1,0)))*Real.exp _ = _
  rw [Section.graph_limit,_root_.sub_zero]
  rfl

lemma normal_deriv (ha : -2 < a) (hu : 0 < u) (hd : 0 < deriv (axis b c a) (1/u)) :
    ∃ d < 0, HasDerivAt (fun t => normal b c (tip a,t)) d u := by
  have ht := ((axis_c b c a).differentiable (by simp) (1/u)).hasDerivAt
  have he : HasDerivAt (fun t => 1/t) (-1/u^2) u :=
    ((hasDerivAt_const u (1:ℝ)).div (hasDerivAt_id' u) hu.ne').congr_deriv (by simp)
  refine ⟨_,?_,(ht.comp u he).congr_of_eventuallyEq ?_⟩
  · exact mul_neg_of_pos_of_neg hd (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  exact (lt_mem_nhds hu : ∀ᶠ t in 𝓝 u, 0 < t).mono fun _ h => normal_tip b c ha h

lemma at_edge (b : Chart (outer M) n) (hM : 1 ≤ M) (hp : ‖ref a‖ < M) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), good b c a 0 := by
  have hi : atFoot (ref a,0) ∈ interior (outer M) := by
    apply Horizontal.inner
    rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
    refine max_le hp.le (max_le ?_ ?_)
    · simpa [atFoot] using (show 0 ≤ M by linarith)
    · simpa [atFoot] using hM
  have ht : Tendsto (fun c : ℝ => edge c a 0) (𝓝[>] 0) (𝓝 (edge 0 a 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  exact ht.eventually (eventually_eventually_nhds.mpr (b.valid_at hi))

structure Cut (b : Chart K n) (c v a u : ℝ) : Prop where
  pos : 0 < u
  valid : good b c a (1/u)
  level : axis b c a (1/u) = v
  slope : 0 < deriv (axis b c a) (1/u)

lemma cuts (h : good b c a 0) (hL : 0 < T) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ u > T, Cut b c v a u := by
  let f := axis b c a
  have hc := axis_c b c a
  have hd := axis_pos b c a
  have hi : ContDiffAt ℝ 1 (fun y : Plane => f y.2-y.1) (0,0) :=
    (hc.contDiffAt.comp _ (f := Prod.snd) contDiffAt_snd).sub contDiffAt_fst
  obtain ⟨r,hr,hs,he,_⟩ := Saddle.implicit_finite (n := 1) le_rfl hi (by simp [f,axis])
    ((hc.differentiable (by simp) 0).hasDerivAt.sub_const 0) hd.ne'
  have ht : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    simpa only [hr] using hs.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), good b c a t :=
    (show ContinuousAt (edge c a) 0 from
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually
        (eventually_eventually_nhds.mpr h)
  filter_upwards [ht.eventually (gt_mem_nhds (one_div_pos.mpr hL)),ht.eventually ha,ht.eventually ((hc.continuous_deriv le_rfl).continuousAt.eventually
    (lt_mem_nhds hd)),he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hvT hv hd' he' hv'
  have hf : f (r v) = v := sub_eq_zero.mp he'
  have hp : 0 < r v := pos_of_mul_pos_left (show 0 < f (r v) from hf.symm ▸ hv')
    (Real.exp_pos _).le
  have hU := one_div_lt_one_div_of_lt hp hvT
  rw [one_div_one_div] at hU
  refine ⟨1/r v,hU,one_div_pos.mpr hp,?_,?_,?_⟩ <;> rw [one_div_one_div] <;> assumption

end CrossZero.UpperArc.Equator
