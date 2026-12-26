module

public import CrossZero.CornerWeight

@[expose] public section

/-! Integrating factor on a common signed-height interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

lemma strip {P : Family → Prop} (h : ∀ᶠ x in 𝓝 tip, P x) :
    ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 origin, ∀ t ∈ Icc (-κ) (3*κ), P (p,t) := by
  obtain ⟨e,he,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT (show 0 < e/4 by positivity)] with κ hκ
  refine Metric.eventually_nhds_iff.mpr ⟨e,he,fun p hp t ht => hh ?_⟩
  simp only [tip,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at hp ⊢
  exact ⟨hp,by constructor <;> linarith [hκ.2,ht.1,ht.2]⟩

lemma small_box {P : Bundle → Prop} (h : ∀ᶠ x in 𝓝 zeroX, P x) :
    ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 origin, ∀ t ∈ Icc (-κ) κ,
      ∀ w ∈ Icc (-κ) κ, P (p,t,w) := by
  obtain ⟨e,he,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT he] with κ hκ
  refine Metric.eventually_nhds_iff.mpr ⟨e,he,fun p hp t ht w hw => hh ?_⟩
  simp only [zeroX,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at hp ⊢
  refine ⟨hp,?_,?_⟩ <;> constructor <;> linarith [hκ.2,ht.1,ht.2,hw.1,hw.2]

namespace Graph

variable (g : Graph c)
def speed (x : Family) := x.2*g.curve x/max (1/2) (g.decay x)
lemma speed_cont : Continuous g.speed :=
  (continuous_snd.mul g.curve_c.continuous).div
    (continuous_const.max g.decay_c.continuous)
    (fun x => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left ..)).ne')

lemma rate {e : End c} : ∀ᶠ x in 𝓝 tip, 1/2 < g.decay x ∧ g.speed x = e.M g x ∧
    (e.edge x.1 < x.2 → 0 < g.speed x) := by
  filter_upwards [g.decay_c.continuous.continuousAt.eventually
    (lt_mem_nhds (show 1/2 < g.decay tip by simp;norm_num)),
    continuousAt_fst.eventually (e.speed g),e.positive g] with x hd he hp
  rw [speed,max_eq_right hd.le]
  exact ⟨hd,(he x.2).symm,fun h => div_pos
    (mul_pos (hp.2.2.2.mp h).1 (mul_pos (hp.2.2.2.mp h).2 (g.pos _))) hp.2.1⟩

namespace Kernel
variable {g} (k : Kernel g)
def E (κ : ℝ) (x : Family) := k.B (localize κ x)
lemma E_c (κ : ℝ) : ContDiff ℝ 16 (k.E κ) :=
  k.smooth.comp (f := localize κ) (by unfold localize par;fun_prop)

lemma E_pos (hκ : 0 < κ) (p : Settings) : 0 < k.E κ (p,3*κ) := by
  have h := (abs_le.mp (k.close (par κ p) 3)).1
  rw [source,Real.smoothTransition.one_of_one_le (by norm_num)] at h
  simp only [E,localize,mul_div_cancel_right₀ _ hκ.ne']
  linarith

lemma laws :
    ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 origin, ∀ t ∈ Icc (-κ) (3*κ),
    g.speed (p,t)*lastD (k.E κ) (p,t) = k.E κ (p,t)-source (t/κ) := by
  have ht : Tendsto (fun κ : ℝ => (κ,(0:Settings))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  have h₁ : ∀ᶠ x in 𝓝 tip, 1/2 < g.decay x :=
    g.decay_c.continuous.continuousAt.eventually
      (lt_mem_nhds (show 1/2 < g.decay tip by simp;norm_num))
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr k.law),strip h₁,
    self_mem_nhdsWithin] with κ h hh hκ
  change 0 < κ at hκ
  have hp : Tendsto (par κ) (𝓝 origin) (𝓝 (κ,0)) := by
    simpa [par] using (show ContinuousAt (par κ) origin by unfold par;fun_prop).tendsto
  filter_upwards [hp.eventually h,hh] with p he hb t ht'
  have hd := hb t ht'
  have h₀ : 0 < g.decay (p,t) := by linarith
  have hy : t/κ ∈ zone :=
    ⟨(le_div_iff₀ hκ).mpr (by linarith [ht'.1]),(div_le_iff₀ hκ).mpr ht'.2⟩
  obtain ⟨d,hδ,he'⟩ := he _ hy
  have hi := hδ.comp t ((hasDerivAt_id' t).div_const κ)
  have hu : arg (par κ p) (t/κ) = (p,t) := arg_local hκ (p,t)
  simp only [drive,hu] at he'
  rw [speed,max_eq_right hd.le,show lastD (k.E κ) (p,t) = d*(1/κ) from hi.deriv]
  change t*g.curve (p,t)/g.decay (p,t)*(d*(1/κ)) =
    k.B (par κ p,t/κ)-source (t/κ)
  field_simp
  field_simp at he'
  linear_combination he'

end Kernel
end Graph
end CrossZero.UpperArc.Corner
