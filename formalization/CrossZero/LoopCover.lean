module

public import CrossZero.LoopTransit

@[expose] public section

/-! Uniform two-sided control up to the endpoint of a close
passage. The comparison point on a passing arc has expanding
coordinate max(t,l), where l is the incoming coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal Transition
variable {a c U ε : ℝ} {e : Cap c a} {p : Settings} {J : ℕ}
    {x : Family} (u : Frame e)

variable {u}

lemma AxisSafe.compare (h : u.AxisSafe p U) (hm : 0 < p.m) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ),(0:ℝ)), ∀ S, u.Passage z.1 U z.2.1 z.2.2 S →
      Mutual S (u.wing p U) ε := by
  let distTo (z : Node) (t : ℝ) := dist
    (poincareEmbed (u.state (z.1,max t z.2.1,z.2.2))) (poincareEmbed (u.axis p t))
  have hc : ∀ᶠ z in 𝓝 (p,(0:ℝ),(0:ℝ)), ∀ t ∈ Icc 0 U, distTo z t < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    let y : Node × ℝ := ((p,0,0),t)
    have hf := continuous_poincareEmbed.continuousAt.comp (f := u.state)
      ((h t ht).2.2 hm)
    let f := fun s : Node × ℝ => (s.1.1,max s.2 s.1.2.1,s.1.2.2)
    have heq : f y = (p,t,0) := by simp [y,f,max_eq_left ht.1]
    have h₁ : ContinuousAt (fun s => poincareEmbed (u.state (f s))) y :=
      hf.comp_of_eq (f := f) (by unfold f;fun_prop) heq
    have h₂ : ContinuousAt (fun s : Node × ℝ => poincareEmbed (u.axis p s.2)) y :=
      hf.comp (f := fun s : Node × ℝ => (p,s.2,0)) (x := y) (by fun_prop)
    exact (h₁.dist h₂).eventually (gt_mem_nhds (by
      simpa only [y,f,max_eq_left ht.1,axis,dist_self] using he))
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp hc
  filter_upwards [Metric.ball_mem_nhds (p,(0:ℝ),(0:ℝ)) hd] with z hz S hp
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hz
  have hz' : |z.2.1| < d ∧ |z.2.2| < d := by
    simpa only [Prod.dist_eq,Real.dist_eq,_root_.sub_zero,max_lt_iff] using hz.2
  have hh' {r v : ℝ} (hr : |r| < d) (hv : v ∈ Icc 0 z.2.2) :=
    hh (y := (z.1,r,v)) (by
      rw [Prod.dist_eq]
      apply max_lt hz.1
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,_root_.sub_zero,_root_.sub_zero,abs_of_nonneg hv.1]
      exact max_lt hr (hv.2.trans_lt ((le_abs_self _).trans_lt hz'.2)))
  constructor
  · intro w hw
    obtain ⟨t,ht,v,hv,rfl⟩ := hp.inside w hw
    refine ⟨_,mem_image_of_mem _ ht,?_⟩
    simpa only [distTo,max_eq_left ht.1] using hh' (by simpa only [abs_zero] using hd : |(0:ℝ)| < d)
      hv t ht
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨v,hv,hv'⟩ := hp.covers t ht
  exact ⟨_,hv',(dist_comm _ _).trans_lt (hh' hz'.1 hv _ ht)⟩

end CrossZero.UpperArc.Peak.Frame
