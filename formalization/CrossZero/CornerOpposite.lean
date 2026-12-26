module

public import CrossZero.CornerIncreasing

@[expose] public section

/-! One root stays strictly positive. The other, expressed in
the reflected chart, crosses zero at the parameter boundary. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Center
variable {l τ β : ℝ} {i : Triangle.Info} {s₀ : Slice}

def opposite (x : Triangle.Info) : Triangle.Info :=
  (x.1.flip,x.2.1,-x.2.2.1,x.2.2.2-x.2.2.1)
lemma opposite_t : Tendsto opposite (𝓝 start) (𝓝 Left.root) := by
  have hh : Continuous opposite := by
    have hf := (Settings.flip_c (n := 1)).continuous
    unfold opposite;fun_prop
  have h0 : opposite start = Left.root := by
    change (rightP.flip,(0:ℝ),- -(-1:ℝ),1- -(-1:ℝ)) = (origin,(0:ℝ),-(1:ℝ),0)
    rw [flip_right];norm_num
  rw [← h0];exact hh.tendsto _

lemma second (ho : Triangle c p τ β l) (hs : 0 < 1+2*(c*p.m)^2*τ) :
    (0 < l-β ↔ τ < 0) := by
  rw [← line_ratio ho,show β*l-l^2 = (β-l)*l by ring,sub_pos]
  exact ⟨fun h => mul_neg_of_pos_of_neg hs (mul_neg_of_neg_of_pos (sub_neg.mpr h) ho.sign),
    fun h => sub_neg.mp (neg_of_mul_neg_left (neg_of_mul_neg_right h hs.le) ho.sign.le)⟩

lemma companion (ho : Triangle c p τ β l) (hl : 0 < l-β) :
    Triangle c p.flip τ (-β) (l-β) := by
  refine ⟨ho.scale,hl,by rw [Settings.flip_δ,ho.drift,neg_zero],ho.high,?_,?_,ho.corner,?_⟩
  · rw [Settings.flip_a,ho.trace,Settings.flip_m];ring
  · rw [Settings.flip_b,ho.low,Settings.flip_m];ring
  · rw [Settings.flip_g,Settings.flip_m];linear_combination ho.root

lemma reflected_allowed (ho : Triangle c p τ β l) (hc : 0 < c)
    (hy : 0 < y) (hl : l-β < y) (b : Chart K (8+1)) :
    allowed b c p.flip (p.flip.m*y) 1 := by
  intro u hu
  have hm := ho.scale
  have hp := (mul_pos hm hy).trans_le hu.1
  have hv := (mul_lt_mul_of_pos_left hl hm).trans_le hu.1
  have he := pi_factor b.A c (ray_physical p.flip u) (add_pos hm hp).ne'
  change b.pi (c,Horizontal.ray p.flip u) =
    c^2*(u^2-p.flip.b*u+p.flip.g+c*p.flip.δ*u^2*(p.flip.m+u)*piFactor b.A (c,Horizontal.ray p.flip u)) at he
  have ht : b.pi (c,Horizontal.ray p.flip u) = c^2*((u-p.m*(l-β))*(u+p.m*l)) := by
    rw [he,Settings.flip_b,Settings.flip_g,Settings.flip_δ,ho.low,ho.drift,ho.poly]
    ring
  rw [Chart.heightSpeed,ht]
  exact mul_pos hp (mul_pos (pow_pos hc _) (mul_pos (sub_pos.mpr hv) (add_pos hp (mul_pos hm ho.sign))))

lemma End.location (e : End c) : ∀ᶠ x in 𝓝 start, Triangle.On c x.1 x.2 →
    e.τ x.1.flip = -x.2.1 ∧ 0 < 1+2*(c*x.1.m)^2*x.2.1 := by
  have ht : Tendsto (fun x : Triangle.Info => (x.1.flip,-x.2.1)) (𝓝 start) (𝓝 tip) := by
    have hh := opposite_t.fst_nhds.prodMk_nhds opposite_t.snd_nhds.fst_nhds.neg
    simpa only [opposite,tip,origin,Left.root,Triangle.start,neg_zero,Function.comp_def] using hh
  have hs : ContinuousAt (fun x : Triangle.Info => 1+2*(c*x.1.m)^2*x.2.1) start := by
    unfold Settings.m;fun_prop
  have hp : 0 < 1+2*(c*start.1.m)^2*start.2.1 := by simp [start,Triangle.start]
  filter_upwards [ht.fst_nhds.eventually e.factor,ht.eventually (e.W_c.continuousAt.eventually
    (lt_mem_nhds (show 0 < e.W tip by simp [tip]))),hs.eventually (lt_mem_nhds hp)]
    with x hx he hp ho
  have h := hx (-x.2.1)
  have hh : H c (x.1.flip,-x.2.1) = 0 := by rw [line_force ho];ring
  rw [hh] at h
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right he.ne')).symm,hp⟩

end CrossZero.UpperArc.Corner
