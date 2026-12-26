module

public import CrossZero.AfterRead
public import CrossZero.DoubleUnits

@[expose] public section

/-! A passage at a prescribed normal level. Its right label has
a smooth positive quotient by the reciprocal terminal angle,
with an exact profile along the limiting family. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {b : Chart K (8+1)} {g : Sector c κ}

structure Profile (g : Sector c κ) (b : Chart K (8+1)) (a e v : ℝ) where
  box : Box g a e
  A : Family → ℝ
  smooth : ContDiffAt ℝ 10 A (baseP,e)
  pos : 0 < A (baseP,e)
  exactA : ∀ᶠ t in 𝓝 e, 0 < t → A (baseP,t) = 1
  moves : ∀ᶠ x in 𝓝 (baseP,e), 0 < x.1.m → 0 < x.2 →
    Above (x.1.actual c).field (g.read x.1 (T a x.2) (1+a))
      (b.read c x.1 (x.1.m*(x.2*A x)) v)

theorem Cut.profile (h : Box g a e) (k : Cut b c a e r v) (hc : 0 < c) :
    Nonempty (Profile g b a e v) := by
  let F (y : Trial) := level g b a y-v
  have hf : ContDiffAt ℝ 10 F ((baseP,e),r) := (k.level_c h).sub contDiffAt_const
  have hf' : F ((baseP,e),r) = 0 := sub_eq_zero.mpr ((level_ref h k.bounds b).trans k.value)
  obtain ⟨d,hd,he⟩ := k.transverse h
  obtain ⟨R,hr,hs,hu,_⟩ := implicit_finite (n := 10) (by decide) hf hf' (he.sub_const v) hd.ne'
  let m (x : Family) := (x,R x)
  have hm : ContDiffAt ℝ 10 m (baseP,e) := contDiffAt_id.prodMk hs
  have hx : m (baseP,e) = ((baseP,e),r) := Prod.ext rfl hr
  have hg := gain_c h k.bounds b
  have hp := gain_pos h k.bounds b
  have ht := k.advance h hc
  rw [← hx] at hg hp ht
  refine ⟨⟨h,gain g b a ∘ m,hg.comp _ hm,hp,?_,?_⟩⟩
  · have hy : Tendsto (fun t => (t,R (baseP,t))) (𝓝 e) (𝓝 (e,r)) := by
      rw [← hr]
      exact tendsto_id.prodMk_nhds (hs.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds tendsto_id))
    filter_upwards [hy.eventually k.range,h.near,
      hy.fst_nhds.eventually_lt hy.snd_nhds k.bounds.1,
      hy.snd_nhds.eventually (gt_mem_nhds k.bounds.2)] with t hv hb hl hr ht
    exact mul_left_cancel₀ ht.ne' ((gain_ref (hb ht.le) ⟨hl,hr⟩ b hv).trans (mul_one t).symm)
  filter_upwards [hm.continuousAt.eventually ht,hu] with x hi hh hm hp
  have hz : level g b a (m x) = v := sub_eq_zero.mp hh
  exact hz ▸ hi hm hp

theorem profiles (h : Box g a e) (hc : 0 < c) (hp : strip b c) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Profile g b a e v) := by
  filter_upwards [cuts hp h.pos ⟨h.lo,h.hi⟩] with v hv
  exact hv.choose_spec.profile h hc

namespace Profile
variable (h : Profile g b a e v)

lemma constant : ∀ᶠ t in 𝓝 e, 0 < t → lastD h.A (baseP,t) = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr h.exactA,(show Tendsto (fun t => (baseP,t)) (𝓝 e) (𝓝 (baseP,e)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.smooth.eventually (by simp))] with t ht hs hp
  have hh : (fun r => h.A (baseP,r)) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [ht,lt_mem_nhds hp] with r hr hu
    exact hr hu
  exact (lastD_eq (n := 9) hs).deriv.symm.trans (hh.deriv_eq.trans (deriv_const _ _))

def unit : UnitAt baseP e where
  A := h.A
  smooth := h.smooth
  pos := h.pos
  rising := by
    rcases h.box.lo.eq_or_lt with he|he
    · simp [← he]
    rw [h.constant.self_of_nhds he,mul_zero,zero_div,add_zero]
    exact one_pos

lemma rate_eq : ∀ᶠ t in 𝓝 e, 0 < t → h.unit.rate (baseP,t) = 1 := by
  filter_upwards [h.constant] with t ht hp
  simp [UnitAt.rate,unit,ht hp]

end Profile
end CrossZero.UpperArc.Double.After
