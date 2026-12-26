module

public import CrossZero.CornerRatesPair

@[expose] public section

/-! Logarithmic derivative identities for both motions with respect
to the same clock. The clock may tend to zero to second order. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}

namespace Pair
variable (h : Pair W c v)
open Real

lemma l_motion : ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 →
    Motion (fun t => h.m (x.1,t)) (fun t => h.L (x.1,t)) (fun t => h.lrate (x.1,t)) x.2 ∧
    HasDerivAt (fun t => log (h.lrate (x.1,t))) (h.dl x/h.m x) x.2 := by
  filter_upwards [h.f.smooth.eventually (by simp),h.V_c.eventually (by simp),h.m_pos,
    h.f.smooth.continuousAt.eventually (lt_mem_nhds h.f.positive),
    h.V_c.continuousAt.eventually (lt_mem_nhds (h.V0.trans_gt one_pos))] with x hc hv hm hu hp hw
  obtain ⟨hs,ht⟩ := max_lt_iff.mp hw
  have hd := sub_pos.mpr ht
  have hl := mul_pos hd hp
  have hm' := hm hw
  have he := pos_of_mul_pos_right hm' (mul_nonneg hs.le hd.le)
  refine ⟨⟨hm',hl,?_⟩,?_⟩
  · refine ((hasDerivAt_id' x.2).mul (lastD_eq (n := 9) hc)).congr_deriv ?_
    change 1*h.f.U x + x.2*lastD h.f.U x = h.L x*h.lrate x/h.m x
    unfold L lrate V m End.M
    field_simp
  have h₁ := ((hasDerivAt_id' x.2).sub_const (h.e.τ x.1)).mul (lastD_eq (n := 8) hv)
  refine (h₁.log hl.ne').congr_deriv ?_
  change (1*h.V x + (x.2-h.e.τ x.1)*lastD h.V x)/((x.2-h.e.τ x.1)*h.V x) = _
  unfold dl m End.M
  field_simp

lemma r_motion : ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 →
    Motion (fun t => h.m (x.1,t)) (fun t => h.R (x.1,t)) (fun t => h.rrate (x.1,t)) x.2 ∧
    HasDerivAt (fun t => log (h.rrate (x.1,t))) (h.dr x/h.m x) x.2 := by
  filter_upwards [h.atten,h.m_pos,h.launch_t.eventually (h.g.smooth.eventually (by simp)),
    h.launch_t.eventually (h.U_c.eventually (by simp)),h.launch_t.eventually
    (h.U_c.continuousAt.eventually (lt_mem_nhds h.U0)),h.R_t.eventually (lt_mem_nhds one_pos)]
    with x hx hm hr hu hp hg hw
  obtain ⟨he,hd⟩ := hx hw
  have hm' := hm hw
  have hj := mul_pos he hp
  refine ⟨⟨hm',hj,?_⟩,?_⟩
  · refine ((lastD_eq (n := 9) hr).comp x.2 (h := fun t => h.d.E (x.1,t)) hd).congr_deriv ?_
    change lastD h.g.R (h.launch x)*(h.d.E x/h.m x) = h.R x*h.rrate x/h.m x
    change 0 < h.g.R (h.launch x) at hg
    unfold R rrate U
    field_simp
  have h₁ := (lastD_eq (n := 8) hu).comp x.2 (h := fun t => h.d.E (x.1,t)) hd
  refine ((hd.mul h₁).log hj.ne').congr_deriv ?_
  change (h.d.E x/h.m x*h.U (h.launch x) +
    h.d.E x*(lastD h.U (h.launch x)*(h.d.E x/h.m x)))/(h.d.E x*h.U (h.launch x)) = _
  unfold dr
  field_simp

def moving (x : Family) :=
  Moving W c v x.1 (fun t => h.Q (x.1,t)) (fun t => h.m (x.1,t))
    (fun t => h.L (x.1,t)) (fun t => h.R (x.1,t))
    (fun t => h.lrate (x.1,t)) (fun t => h.rrate (x.1,t)) x.2

lemma motion : ∀ᶠ x in 𝓝 tip, h.live x → h.moving x := by
  filter_upwards [h.l_motion,h.r_motion,h.gates] with x hl hr hg hx
  exact ⟨(hg hx).1,(hl hx.2).1,(hr hx.2).1,(hg hx).2.2⟩

lemma nearby : ∀ᶠ x in 𝓝 tip, h.live x → ∀ᶠ y in 𝓝 x, h.moving y := by
  filter_upwards [eventually_eventually_nhds.mpr h.motion,h.live_near] with x hx hh hm
  exact (hh hm).mp hx

end Pair
end CrossZero.UpperArc.Corner
