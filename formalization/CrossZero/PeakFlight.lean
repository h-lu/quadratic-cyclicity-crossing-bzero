module

public import CrossZero.PeakClock

@[expose] public section

/-! The ramified transit is a genuine segment, above the bottom
section throughout, after conversion to the original clock. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal Fiber
variable {a c : ℝ} {e : Cap c a} (u : Frame e) {p : Settings}

def Valid (z : Node) := (c*z.1.m)^2 < u.level z ∧ 0 < u.duration z ∧
  ContinuousAt u.duration z ∧ (0 < z.1.m →
    Jet (u.lift z.1) z (u.direction z)
      (((c*z.1.m)/u.duration z) • (z.1.actual c).field.eval (u.lift z.1 z)))

lemma valid (hc : 0 < c) : ∀ᶠ z in 𝓝 (tip a), u.Valid z := by
  have ht : ContDiffAt ℝ 16 (fun z => footY (u.back z)) (tip a) :=
    footY_c.contDiffAt.comp _ (f := u.back) u.back_c
  have hE : ContDiffAt ℝ 16 e.height (footY (u.back (tip a))) := by
    rw [u.back_tip];exact e.height_c
  have hl : ContDiffAt ℝ 16 u.level (tip a) := hE.comp _ (f := fun z => footY (u.back z)) ht
  have hd : ContDiffAt ℝ 15 u.duration (tip a) := u.clock_c.mul (hl.of_le (by norm_num))
  have hh : 0 < u.duration (tip a) := by
    rw [duration,u.clock0,level,u.back_tip]
    exact mul_pos (pos_pos a) (by change 0 < e.height (ref a,0);simp)
  have hq : ContinuousAt (fun z : Node => (c*z.1.m)^2) (tip a) := by unfold Settings.m;fun_prop
  have hz : (c*(tip a).1.m)^2 < u.level (tip a) := by
    rw [level,u.back_tip]
    change (c*(ref a).m)^2 < e.height (ref a,0)
    rw [e.height_ref]
    simp [ref]
  have h₁ := ((hl.continuousAt.sub hq).eventually (lt_mem_nhds (sub_pos.mpr hz))).mono
    (fun _ h => sub_pos.mp h)
  exact h₁.and
    ((hd.continuousAt.eventually (lt_mem_nhds hh)).and
      (((hd.eventually (by simp)).mono (fun _ h => h.continuousAt)).and (u.lift_jet hc)))

theorem flight {x y : Plane} (hc : 0 < c) (hm : 0 < p.m)
    (h : Ramified.Flight u.rate u.Valid p x y) :
    Above (p.actual c).field (u.lift p (p,x)) (u.lift p (p,y)) := by
  obtain ⟨l,r,k,rfl,rfl,hh⟩ := h
  let z := fun t => (p,l t,r t)
  let w := fun t => k t*((c*p.m)/u.duration (z t))
  let γ := fun t => u.lift p (z t)
  have hz (t) (ht : t ∈ I) : HasDerivAt z (k t • u.direction (z t)) t := by
    have h' := hh t ht
    apply ((hasDerivAt_const t p).prodMk (h'.2.2.2.2.2.1.prodMk h'.2.2.2.2.2.2)).congr_deriv
    simp only [direction,z,Prod.smul_mk,smul_zero,smul_eq_mul]
    congr 2
    ring
  have hw (t) (ht : t ∈ I) : 0 < w t :=
    mul_pos (hh _ ht).2.2.1 (div_pos (mul_pos hc hm) (hh _ ht).2.2.2.2.1.2.1)
  have hcw : ContinuousOn w I := by
    intro t ht
    have hi := hh t ht
    exact (hi.2.2.2.1.mul (continuousAt_const.div
      (hi.2.2.2.2.1.2.2.1.comp (f := z) (hz t ht).continuousAt) hi.2.2.2.2.1.2.1.ne')).continuousWithinAt
  have hd (t) (ht : t ∈ I) : HasDerivAt γ (w t • (p.actual c).field.eval (γ t)) t := by
    have hj := (hh t ht).2.2.2.2.1.2.2.2 hm
    have hh' := (jet_scale hj (k t)).along (γ := z) (hz t ht)
    rw [smul_smul] at hh'
    exact hh'
  obtain ⟨R,hR,η,hη,h₀,h₁,he⟩ := Saddle.reclock hw hcw hd
  refine ⟨R,hR,η,hη,h₀,h₁,?_⟩
  intro t ht
  obtain ⟨s,hs,he'⟩ := he t ht
  rw [he']
  unfold γ lift
  rw [original_q,one_lt_div (pow_pos (mul_pos hc hm) 2)]
  exact (hh _ hs).2.2.2.2.1.1

end CrossZero.UpperArc.Peak.Frame
