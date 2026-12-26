module

public import CrossZero.EquatorNumerator
public import CrossZero.OrientationField

@[expose] public section

/-! Remove the exact zero of the numerator at s=0, then divide
by a positive unit shared by both slow scales. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Fiber
abbrev Batch := (ℝ × Settings) × ℝ

def moveTime (y : Batch) : Zoom := (y.1.1,y.1.2,y.2)
def putTime (z : Zoom) : Batch := ((z.1,z.2.1),z.2.2)
@[fun_prop] lemma moveTime_c {n : ℕ∞ω} : ContDiff ℝ n moveTime := by unfold moveTime;fun_prop
@[fun_prop] lemma putTime_c {n : ℕ∞ω} : ContDiff ℝ n putTime := by unfold putTime;fun_prop

variable (f g)

def den (z : Zoom) :=
  (f.U (zoom z)+g.U (zoom (revZ z))) *
    (1+z.2.2^2*(f.U (zoom z)*g.U (zoom (revZ z))))/(1+z.2.2)

def H (z : Zoom) := divide (numerator f g ∘ moveTime) (putTime z)/den f g z

lemma H_eq (z : Zoom) (hd : 0 < den f g z) :
    z.2.2 * den f g z * H f g z = numerator f g z := by
  rw [H,mul_assoc,mul_div_cancel₀ _ hd.ne']
  have he := divide_mul (numerator f g ∘ moveTime) (putTime z)
  simpa only [Function.comp_apply,moveTime,putTime,numerator_zero,_root_.sub_zero] using he

lemma den_c (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 8 (den f g) (0,p,0) ∧ 0 < den f g (0,p,0) := by
  have hf := (f.smooth_part hd hk ha).2.2
  have hg := (g.smooth_part (p := p.flip) (by simp [hd]) hk (by simp [ha])).2.2.comp
    ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  refine ⟨((hf.add hg).mul (contDiffAt_const.add ((contDiffAt_snd.snd.pow 2).mul
    (hf.mul hg)))).div (contDiffAt_const.add contDiffAt_snd.snd) (by norm_num),?_⟩
  rw [den,revZ_zoom,zoom_tip hd hk ha,tip_swap]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero,mul_one,div_one]
  exact add_pos f.pos g.pos

lemma H_c (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 7 (H f g) (0,p,0) := by
  have hn := (numerator_c f g hd hk ha).comp (((0:ℝ),p),(0:ℝ))
    (f := moveTime) moveTime_c.contDiffAt
  have he := (divide_smooth_zero (n := 6) hn).comp ((0:ℝ),p,0) (f := putTime) putTime_c.contDiffAt
  obtain ⟨hu,hv⟩ := den_c f g hd hk ha
  exact he.div (hu.of_le (by norm_num)) hv.ne'

def height (c : ℝ) (z : Zoom) := top c (zoom z)

lemma sign (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < z.1 → 0 < (zoom z).1.m → 0 < z.2.2 →
      (field c z).openTurn (height c z) →
        ∃ e > 0, deriv ((field c z).D 1) (height c z) = e * H f g z := by
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,0)
  rw [zoom_tip hd hk ha] at ht
  obtain ⟨hu,hv⟩ := den_c f g hd hk ha
  filter_upwards [ht.eventually (near f g),ht.eventually (gradient f g),
    hu.continuousAt.eventually (lt_mem_nhds hv)] with z hz hg hn hr hm hs ho
  rw [← actual_zoom,height] at ho ⊢
  have hδ : 0 < scaleD c z := pow_pos (mul_pos f.station.exit.scale hr) _
  obtain ⟨e,he,hh⟩ := hg hm hs ho _ hδ
  rw [← numerator_eq f g hr (hz hm hs),← H_eq f g z hn,Params.D_deriv_factor] at hh
  refine ⟨e*(z.2.2*den f g z)/scaleD c z,div_pos (mul_pos he (mul_pos hs hn)) hδ,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hδ.ne',mul_comm _ (scaleD c z),hh]
  ring

end CrossZero.UpperArc.Equator
