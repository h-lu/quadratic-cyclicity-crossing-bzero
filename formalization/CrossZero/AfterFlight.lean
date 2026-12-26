module

public import CrossZero.AfterStart

@[expose] public section

/-! Smooth dependence of the true outgoing flight up to every
fixed intermediate angle. Only an interior segment is continued,
so the transverse denominator stays strictly positive. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}
variable (h : Box g a e) (hr : r ∈ Ioo e (endR a))

lemma launch_ref (h : Box g a e) (r : ℝ) :
    launch g a ((baseP,e),r) = (((baseP,T a e),run a r),1+a,1-T a e) :=
  Prod.ext rfl (initial_ref h)

include h hr
lemma finish_ref :
    finish g a ((baseP,e),r) = (1/r,T a r-T a e) := by
  have he := (reference c h.pos h.lo hr).end_eq (Equator.flow_c (r := 1) c)
  rw [finish,launch_ref h,he,path,mul_one,run,add_sub_cancel,track,W,one_div_one_div]

lemma finish_c : ContDiffAt ℝ 16 (finish g a) ((baseP,e),r) := by
  have ht := ((reference c h.pos h.lo hr).local (n := 15) (Equator.domain_open c)
    (Equator.flow_c c)).1
  rw [← launch_ref h] at ht
  exact ht.comp _ (f := launch g a) (launch_c h (h.lo.trans_lt hr.1))

lemma flight (hc : 0 < c) :
    ∀ᶠ y : Trial in 𝓝 ((baseP,e),r), 0 < y.1.1.m → 0 < y.1.2 →
      Above (y.1.1.actual c).field (g.read y.1.1 (T a y.1.2) (1+a))
        (Equator.read c (data a y.1) (finish g a y)) := by
  have hd := ((reference c h.pos h.lo hr).local (n := 15) (Equator.domain_open c)
    (Equator.flow_c c)).2
  rw [← launch_ref h] at hd
  have ht := launch_c h (h.lo.trans_lt hr.1)
  have hl : ContinuousAt (fun y : Trial => T a y.1.2+mass c a y.1) ((baseP,e),r) :=
    ht.continuousAt.fst.fst.snd.add ht.continuousAt.snd.snd
  have he : 0 < T a e+mass c a (baseP,e) := by simp [mass_ref]
  have hv := (slope_ok c (-2)).mono (fun _ hi => hi.1)
  filter_upwards [ht.continuousAt.eventually hd,ht.continuousAt.fst.snd.eventually
    (lt_mem_nhds (run_pos h.pos ⟨h.lo.trans_lt hr.1,hr.2⟩)),
    continuousAt_fst.fst.eventually hv,hl.eventually (lt_mem_nhds he),
    continuousAt_fst.snd.eventually (gt_mem_nhds h.below)] with y hy hq hs hu he' hm hp
  have hy' := T_pos h.pos ⟨hp,he'⟩
  obtain ⟨w,hw,hw'⟩ := hy
  have hh := general_arc (x := data a y.1) (z := initial g a y.1) hc hm hy' hq hw
  rw [read_initial g a hy' hs hu] at hh
  rw [finish,hw']
  exact hh

end CrossZero.UpperArc.Double.After
