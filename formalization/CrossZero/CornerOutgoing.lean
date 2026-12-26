module

public import CrossZero.CornerLine

@[expose] public section

/-! Position and transverse sign of the right exit near the
limiting orbit X=1. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

namespace Frame
variable (r : Frame c) {e : End c} (d : Factor e r.g)

def stage (κ : ℝ) (x : Family) : Bundle := (x.1,κ,-(κ*x.2/d.E (x.1,κ)))
def cutPt (κ : ℝ) (x : Family) := r.back (r.stage d κ x)
def launch (κ : ℝ) (x : Family) : Bridge.Launch := (x.1.flip,r.out d κ x)
@[simp] lemma stage_zero (κ : ℝ) (p : Settings) : r.stage d κ (p,0) = (p,κ,0) := by
  simp [stage]

structure Right (κ : ℝ) : Prop where
  pos : 0 < κ
  active : 0 < d.E (origin,κ)
  inverse : ContDiffAt ℝ 17 r.back (origin,κ,0)
  factors : ∀ᶠ x in 𝓝 (origin,κ,(0:ℝ)), (r.back x).1 = x.1 ∧
    (r.back x).2.2 = r.g.curve (x.1,(r.back x).2.1)+x.2.2*Real.exp (-(r.f.b (r.back x)).2)
  axis : ∀ᶠ p in 𝓝 origin, r.back (p,κ,0) = (p,κ,r.g.curve (p,κ))
  literal : ∀ᶠ t in 𝓝 κ, 0 ≤ t → r.g.curve (origin,t) = t
  line : ∀ᶠ x in 𝓝 start, Triangle.On c x.1 x.2 → r.g.offset x.1 x.2.1 x.2.2.2 κ = 0

lemma outgoing : ∀ᶠ κ in 𝓝[>] (0:ℝ), r.Right d κ := by
  have ht : Tendsto (fun κ : ℝ => (origin,κ,(0:ℝ))) (𝓝[>] 0) (𝓝 zeroX) :=
    tendsto_const_nhds.prodMk_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  have hu : Tendsto (fun κ : ℝ => (origin,κ)) (𝓝[>] 0) (𝓝 tip) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,hu.eventually d.positive,
    ht.eventually (r.back_c.eventually (by simp)),ht.eventually (eventually_eventually_nhds.mpr r.factors),
    hu.eventually (eventually_eventually_nhds.mpr r.axis),
    (eventually_eventually_nhds.mpr r.g.base_curve).filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds),r.g.uniform e] with κ hp he hc hf ha hb hl
  refine ⟨hp,he (by rw [e.edge0];exact hp),hc,hf.mono fun _ h => ⟨h.1,h.2.2⟩,?_,hb,hl⟩
  exact (show ContinuousAt (fun p => (p,κ)) origin by fun_prop).eventually ha

namespace Right
variable {r} {d : Factor e r.g} (h : r.Right d κ)
include h

lemma stage_c : ContDiffAt ℝ 16 (r.stage d κ) tip := by
  have hd : ContDiffAt ℝ 16 (fun x : Family => d.E (x.1,κ)) tip :=
    d.smooth.contDiffAt.comp tip (f := fun x : Family => (x.1,κ)) (by fun_prop)
  exact contDiffAt_fst.prodMk (contDiffAt_const.prodMk
    (((contDiffAt_const.mul contDiffAt_snd).div hd h.active.ne').neg))

lemma cut_c : ContDiffAt ℝ 16 (r.cutPt d κ) tip := by
  have hc := h.inverse.of_le (show 16 ≤ (17:ℕ∞ω) by norm_num)
  rw [← r.stage_zero d κ origin] at hc
  exact hc.comp _ (f := r.stage d κ) h.stage_c

lemma cut0 : r.cutPt d κ tip = (origin,κ,κ) := by
  rw [cutPt,tip,r.stage_zero,h.axis.self_of_nhds,h.literal.self_of_nhds h.pos.le]

lemma out_c : ContDiffAt ℝ 16 (r.out d κ) tip := by
  have ht := h.cut_c.snd.fst
  have hp := h.cut_c.snd.snd
  have hd : ContDiffAt ℝ 16 (fun x : Family => Peak.d c x.1) tip := by
    unfold Peak.d Settings.m Settings.δ;fun_prop
  have hn : (r.cutPt d κ tip).2.1 ≠ 0 := by rw [h.cut0];exact h.pos.ne'
  exact (((hp.div ht hn).sub (hd.mul ht)).neg).prodMk (contDiffAt_const.div ht hn)

lemma out0 : r.out d κ tip = UpperArc.line 0 1 (1/κ) := by
  change Params.reflect (point c origin (r.cutPt d κ tip).2) = _
  rw [h.cut0]
  simp [Params.reflect,point,Peak.d,origin,UpperArc.line,base,h.pos.ne']

lemma offset : ∃ V : ℝ → ℝ, DifferentiableAt ℝ V 0 ∧ 0 < V 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), off 0 1 (r.out d κ (origin,t)) = t*V t := by
  let Y (t : ℝ) := r.cutPt d κ (origin,t)
  let B (t : ℝ) := Real.exp (-(r.f.b (Y t)).2)
  let V (t : ℝ) := κ/d.E (origin,κ)*B t/(Y t).2.1
  have hy : DifferentiableAt ℝ Y 0 :=
    (h.cut_c.differentiableAt (by norm_num)).comp 0 (f := fun t => (origin,t)) (by fun_prop)
  have ht : 0 < (Y 0).2.1 := by rw [show Y 0 = _ from h.cut0];exact h.pos
  have hb : DifferentiableAt ℝ B 0 :=
    (((r.f.smooth.differentiable (by norm_num) _).comp 0 (f := Y) hy).snd.neg).exp
  have hx : Tendsto (fun t => r.stage d κ (origin,t)) (𝓝 0) (𝓝 (origin,κ,0)) := by
    rw [← r.stage_zero d κ origin]
    exact h.stage_c.continuousAt.tendsto.comp (continuousAt_const.prodMk continuousAt_id)
  have hz : Tendsto (fun t => (Y t).2.1) (𝓝 0) (𝓝 κ) := by
    simpa only [show (Y 0).2.1 = κ by rw [show Y 0 = _ from h.cut0]] using
      hy.continuousAt.snd.fst.tendsto
  refine ⟨V,(hb.const_mul _).div hy.snd.fst ht.ne',
    div_pos (mul_pos (div_pos h.pos h.active) (Real.exp_pos _)) ht,?_⟩
  filter_upwards [hx.eventually h.factors,hz.eventually h.literal,hz.eventually (lt_mem_nhds h.pos)]
    with t hf he hp
  have hu : (Y t).2.2 = (Y t).2.1+(-(κ*t/d.E (origin,κ)))*B t :=
    hf.2.trans (congrArg (fun v => v+(-(κ*t/d.E (origin,κ)))*B t) (he hp.le))
  change off 0 1 (Params.reflect (point c origin (Y t).2)) = t*V t
  simp only [off,Params.reflect,point,hu,base,Peak.d,origin,m_limit,mul_zero,zero_mul,zero_pow,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,_root_.sub_zero,div_one,V]
  have hd := h.active
  field_simp
  ring

end Right
end Frame
end CrossZero.UpperArc.Corner
