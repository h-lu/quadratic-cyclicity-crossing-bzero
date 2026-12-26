module

public import CrossZero.AfterDivide

@[expose] public section

/-! The divided numerator on the limiting face has slope
2 minus the reciprocal terminal angle, also at its zero endpoint. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {b : Chart K (8+1)} {g : Sector c κ}
variable {d : g.Timing} {N : ℕ} {w : Weight b (N+1)} {f : Leg w c v 2}
open Center
namespace Profile
variable (h : Profile g b a e v) (d) (hc : 0 < c) (f) (hr : Station w c v (-2) 1)

lemma off_face :
    ∀ᶠ t in 𝓝 e, 0 < t → ∀ p : Settings, p.δ = 0 → p.k = 1 → p.a = 2 →
      h.form d f hc (0,p,t) = (t-2)*p.g - p.m*(p.m*t+p.b) := by
  filter_upwards [h.exactA,h.rate_eq] with t ht hv hp p hd hk ha
  have he := (h.patch d hc).numerator_face f (p := p) hd hk ha (t := t) (tag0 h.box t)
  rw [h.factor d f hc] at he
  have hl : (h.patch d hc).R (hub t) = t := (congrArg (t*·) (ht hp)).trans (mul_one _)
  have hj : (h.patch d hc).J (hub t) = (1-t)^2 :=
    (congrArg ((1-t)^2*·) (hv hp)).trans (mul_one _)
  rw [hl,hj] at he
  apply mul_left_cancel₀ hp.ne'
  exact he.trans (by ring)

include hr

lemma at_origin (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    h.form d f hc (0,p,e) = (e-2)*p.g - p.m*(p.m*e+p.b) := by
  have hi := (h.form_c d f hc hr hd hk ha).continuousAt
  have ht : Tendsto (fun t => ((0:ℝ),p,t)) (𝓝[>] e) (𝓝 ((0:ℝ),p,e)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)
  have hh : ContinuousAt (fun t => (t-2)*p.g - p.m*(p.m*t+p.b)) e := by fun_prop
  apply tendsto_nhds_unique_of_eventuallyEq (hi.tendsto.comp ht)
    (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi e)))
  filter_upwards [(h.off_face d f hc).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hp
  exact ht (h.box.lo.trans_lt hp) p hd hk ha

def shape : Shape (h.form d f hc ∘ position c e) where
  m := -1
  n := e-2
  negative := by norm_num
  affine := by
    constructor
    · intro G A
      have hf := h.form_c d f hc hr (p := profile 2 1 G A) rfl rfl rfl
      have hh : position c e (originD 0 G A) = (0,profile 2 1 G A,e) := by simp
      rw [← hh] at hf
      exact (hf.of_le (by norm_num)).comp _ (f := position c e) (position_c c e G A 6)
    intro G A
    change h.form d f hc (position c e (originD 0 G A)) = _
    rw [position0,add_zero,h.at_origin d f hc hr rfl rfl rfl]
    change (e-2)*(G+1)-1*(1*e+(A-2)) = _
    ring
  side := 1
  sign := one_ne_zero
  slope := fun t => 2-(e+t)
  drop := -1
  dec := by norm_num
  deriv := ((hasDerivAt_id' (0:ℝ)).const_add e).const_sub 2
  face := by
    have ht : Tendsto (fun t => e+1*t) (𝓝[>] (0:ℝ)) (𝓝 e) := by
      simpa using ((show ContinuousAt (fun t => e+1*t) 0 by fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [ht.eventually (h.off_face d f hc),self_mem_nhdsWithin] with t ht hp
    have hp' : 0 < e+1*t := add_pos_of_nonneg_of_pos h.box.lo (mul_pos one_pos hp)
    refine ⟨-1,e+1*t-2,0,by ring,fun G A => ?_⟩
    rw [Function.comp_apply,position0,ht hp' _ rfl rfl rfl]
    change (e+1*t-2)*(G+1)-1*(1*(e+1*t)+(A-2)) = _
    ring

def test : Test (h.patch d hc) f where
  station := hr
  shared := h.shared d hc
  admitted := h.admission d f hc hr
  form := h.form d f hc
  normalize := h.normalize d f hc
  shape := h.shape d f hc hr
  outer p hd hk ha hm hg := by
    have he : h.form d f hc (0,p,e) < 0 := by
      rw [h.at_origin d f hc hr hd hk ha,hm,hg]
      linarith [h.box.below]
    exact ((h.form_c d f hc hr hd hk ha).continuousAt.eventually
      (gt_mem_nhds he)).mono fun _ hi _ => hi

end Profile
end CrossZero.UpperArc.Double.After
