module

public import CrossZero.EquatorPair
public import CrossZero.PeakAxis

@[expose] public section

/-! Exact cancellation on the second centre locus including
arbitrarily small positive reciprocal height. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
open Center
variable (f : Leg w c v a) (g : Leg w c v (-a))

lemma permitted {l : ℝ} (b : Chart K (8+1)) (hc : 0 < c) (hm : 0 < p.m) (hl : 0 < l)
    (hd : p.δ = 0) (hg : p.b^2 < 4*p.g) : allowed b c p (p.m*l) 1 := by
  intro u hu
  have hp := (mul_pos hm hl).trans_le hu.1
  have he := pi_factor b.A c (ray_physical p u) (add_pos hm hp).ne'
  change b.pi (c,Horizontal.ray p u) =
    c^2*(u^2-p.b*u+p.g+c*p.δ*u^2*(p.m+u)*piFactor b.A (c,Horizontal.ray p u)) at he
  rw [Chart.heightSpeed,he,hd,mul_zero,zero_mul,zero_mul,zero_mul,add_zero]
  exact mul_pos hp (mul_pos (pow_pos hc _) (by nlinarith [sq_nonneg (2*u-p.b)]))

lemma axis_gap (c : ℝ) (ha : |a| < 2) :
    ∀ᶠ x in 𝓝 (basePt 1 0,a), x.1 ∈ cone →
      (Center.axis c x).1.b^2 < 4*(Center.axis c x).1.g := by
  let p (x : Slice) := Center.normal c x.1 x.2 0 0 0
  have hp : ContinuousAt p (basePt 1 0,a) :=
    ((Center.normal_c c 1 0 a 0 0 0 1).continuousAt.comp (x := (basePt 1 0,a))
      (f := fun x : Slice => (((x,0),0),0))
      (((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const).prodMk
        continuousAt_const)).snd.fst
  have hv : ∀ᶠ x in 𝓝 (basePt 1 0,a), (p x).b^2 < 4*(p x).g := by
    apply (hp.snd.fst.snd.pow 2).eventually_lt (continuousAt_const.mul hp.snd.snd.fst)
    change (p _).b^2 < 4*(p _).g
    simp only [p,normal0,Settings.b,Settings.g]
    nlinarith [abs_lt.mp ha |>.1,abs_lt.mp ha |>.2]
  filter_upwards [hv] with x hx hm
  have he : Center.axis c x = zoom (normalized c x.1 x.2 0 0 0) := by simp [Center.axis,raw_eq]
  rw [he]
  change (x.1.1.1*(p x).b)^2 < 4*(x.1.1.1^2*(p x).g)
  rw [mul_pow,mul_left_comm 4]
  exact mul_lt_mul_of_pos_left hx (pow_pos hm _)

include f g in
lemma axis_pass (ha : |a| < 2) :
    ∀ᶠ x in 𝓝 (basePt 1 0,a), Peak.inward x →
      ((Center.axis c x).1.actual c).passes (top c (Center.axis c x)) := by
  have ht := (Center.axis_c c a 1 0).tendsto
  rw [axis0] at ht
  filter_upwards [ht.eventually (near f g),axis_gap c ha] with x hx hg hm
  have h := (hx hm.1 hm.2).gates
  apply h.domain.mpr
  exact ⟨permitted b h.left.scale h.left.ratio h.left.sign rfl (hg hm.1),
    permitted b h.right.scale h.right.ratio h.right.sign (by simp [Center.axis,raw,Settings.δ])
      (by simpa only [Settings.flip_b,Settings.flip_g,neg_sq] using hg hm.1)⟩

include f g in
theorem axis_exact (ha : |a| < 2) :
    ∀ᶠ x in 𝓝 (basePt 1 0,a), Peak.inward x →
      ((Center.axis c x).1.actual c).f (top c (Center.axis c x)) = 0 ∧
      ∀ d, ((Center.axis c x).1.actual c).D d =ᶠ[𝓝 (top c (Center.axis c x))] fun _ => 0 := by
  have ht := (Center.axis_c c a 1 0).tendsto
  rw [axis0] at ht
  have hh := ((actual_c (r := 1) c).continuous.tendsto (atLimit a 1))
  rw [actual_limit] at hh
  filter_upwards [ht.eventually (open_near f g 4),axis_phase f.station.exit.scale a 1 0,
    axis_pass f g ha,ht.fst_nhds.eventually (hh.eventually center_near)] with x hx he hp hc hm
  have ho := hx hm.1 hm.2
  have hv := hc (he hm.1) rfl _ ho.1.le (ho.2.mp (hp hm))
  exact ⟨sub_eq_zero.mpr hv.self_of_nhds,test_zero hv⟩

end CrossZero.UpperArc.Equator
