module

public import CrossZero.CornerGraph

@[expose] public section

/-! Invariance, the exact limiting orbit, and the vertical
linearization on the graph. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

namespace Graph
variable (g : Graph c)

def curve (x : Family) := H c x*g.m x
def decay (x : Family) := A c x - 2*C c x.1*g.curve x + x.2*lastD g.curve x

lemma curve_c : ContDiff ℝ 19 g.curve := (H_c _).mul g.smooth

lemma decay_c : ContDiff ℝ 18 g.decay := by
  have hg := g.curve_c.of_le (show 18 ≤ (19:ℕ∞ω) by norm_num)
  have hd : ContDiff ℝ 18 (lastD g.curve) :=
    contDiff_iff_contDiffAt.mpr fun _ => lastD_smooth (n := 18) g.curve_c.contDiffAt
  exact ((A_c _).sub ((contDiff_const.mul ((C_c _).comp contDiff_fst)).mul hg)).add
    (contDiff_snd.mul hd)

@[simp] lemma at_tip : g.m tip = 1 := by
  have hh := g.law.self_of_nhds
  simp [residual,tip] at hh
  linarith

@[simp] lemma curve_tip : g.curve tip = 0 := by simp [curve,tip]
@[simp] lemma decay_tip : g.decay tip = 1 := by
  rw [decay,curve_tip]
  simp [tip]

lemma dc (x : Family) : lastD g.curve x =
    lastD (H c) x*g.m x+H c x*lastD g.m x :=
  ((lastD_eq (n := 18) (H_c c).contDiffAt (x := x)).mul
    (lastD_eq (n := 18) g.smooth.contDiffAt (x := x))).deriv

@[simp] lemma dc_tip : lastD g.curve tip = 1 := by
  rw [g.dc,g.at_tip];simp [tip]

lemma tangent : ∀ᶠ x in 𝓝 tip, x.2*g.curve x*lastD g.curve x = G c x (g.curve x) := by
  filter_upwards [g.law] with x hx
  rw [g.dc]
  unfold residual at hx
  unfold G curve
  linear_combination -H c x*hx

lemma base_eq : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → g.m (origin,t) = 1 := by
  have ht : Tendsto (fun t => (origin,t)) (𝓝 0) (𝓝 tip) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨b,hb,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht.eventually g.law) |>.choose_spec
  let f (t : ℝ) := (g.m (origin,t)-1)^2
  have hc : Differentiable ℝ f := by
    have hm := g.smooth.differentiable (by norm_num)
    unfold f;fun_prop
  have h : AntitoneOn f (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuous.continuousOn hc.differentiableOn
    rw [interior_Icc]
    intro t hq
    have he := hh (show t ∈ Ioo _ b from ⟨hb.1.trans hq.1,hq.2⟩)
    simp [residual] at he
    have hd : HasDerivAt f _ t :=
      ((lastD_eq (n := 18) g.smooth.contDiffAt (x := (origin,t))).sub_const 1).pow 2
    rw [hd.deriv]
    have hp := mul_pos (mul_pos hq.1 hq.1) (g.pos (origin,t))
    apply nonpos_of_mul_nonpos_right _ hp
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    have hl := sq_nonneg (g.m (origin,t)-1)
    dsimp only at *
    linear_combination -2*(g.m (origin,t)-1)*he + 2*hl
  filter_upwards [gt_mem_nhds hb.2] with t ht' ht
  have hh := h (left_mem_Icc.mpr hb.2.le) ⟨ht,le_of_lt ht'⟩ ht
  have h₀ : f 0 = 0 := by simp only [f,show g.m (origin,0) = 1 from g.at_tip];norm_num
  rw [h₀] at hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))

lemma base_curve : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → g.curve (origin,t) = t := by
  filter_upwards [g.base_eq] with t ht hp
  simp [curve,ht hp]

end Graph
end CrossZero.UpperArc.Corner
