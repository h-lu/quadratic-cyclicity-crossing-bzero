module

public import CrossZero.HeightGap
public import CrossZero.Trapping

@[expose] public section

/-! A periodic orbit returning to a high level cannot start to the
left of the local stable graph while low. The argument uses the exact
polynomial factorization for every horizontal coordinate. -/
noncomputable section
open Filter Set Topology Metric
open scoped ContDiff
namespace CrossZero.Saddle

lemma first_ascent {q : ℝ → ℝ} {S m : ℝ} (hc : Continuous q)
    (hS : 0 ≤ S) (h0 : q 0 < m) (hm : m < q S) :
    ∃ T > 0, q T = m ∧ (∀ s ∈ Icc 0 T, q s ≤ m) ∧
      ∀ v, HasDerivAt q v T → 0 ≤ v := by
  have hk : IsCompact (Icc (0:ℝ) S ∩ {s | q s = m}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hS hc.continuousOn (show m ∈ Icc (q 0) (q S)
    from ⟨h0.le,hm.le⟩)
  obtain ⟨T,⟨hT,hq⟩,ht⟩ := hk.exists_isLeast ⟨u,hu,he⟩
  change q T = m at hq
  have hp : 0 < T := hT.1.lt_of_ne (fun h => h0.ne (h ▸ hq))
  have hb (s) (hs : s ∈ Icc 0 T) : q s ≤ m := by
    by_contra! h
    obtain ⟨r,hr,he'⟩ := intermediate_value_Icc hs.1 hc.continuousOn
      (show m ∈ Icc (q 0) (q s) from ⟨h0.le,h.le⟩)
    have htr := ht (show r ∈ Icc (0:ℝ) S ∩ {s | q s = m} from
      ⟨⟨hr.1,hr.2.trans (hs.2.trans hT.2)⟩,he'⟩)
    exact h.ne (he'.symm.trans (congrArg q (le_antisymm hr.2 (hs.2.trans htr))))
  refine ⟨T,hp,hq,hb,?_⟩
  intro v hd
  by_contra! hn
  obtain ⟨s,hs,hts,hg⟩ := ((Chords.signs_of_deriv_neg hd hn).1.and
    ((show ∀ᶠ s in 𝓝[<] T, s < T from self_mem_nhdsWithin).and
      ((eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds))).exists
  exact hs.not_ge (hq.symm ▸ hb s ⟨hg.le,hts.le⟩)

variable {d : ℝ}

namespace Curves
variable (c : Curves d)

def Wall (p : Params) (m : ℝ) : Prop := ∀ v ∈ Icc (0:ℝ) m,
  ContDiffAt ℝ 12 c.f (p,v) ∧ lastD c.f (p,v) * Y p (c.f (p,v)) v = X p (c.f (p,v)) v

lemma wall : ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), c.Wall z.1 z.2 := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp ((c.fc.eventually (by norm_num)).and c.stable)
  filter_upwards [ball_mem_nhds (ref d,(0:ℝ)) hr] with z hz v hv
  rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right z.2,Real.norm_eq_abs,
    abs_of_nonneg (hv.1.trans hv.2)] at hz
  apply hs (y := (z.1,v))
  rw [Prod.dist_eq,max_lt_iff,dist_zero_right v,Real.norm_eq_abs,abs_of_nonneg hv.1]
  exact ⟨hz.1,hv.2.trans_lt hz.2⟩

set_option maxHeartbeats 650000 in
lemma left_stays {p : Params} {m T : ℝ} {γ : ℝ → Plane} (h : c.Wall p m)
    (hT : 0 ≤ T) (hd : Segment p.field γ T)
    (hq : ∀ s ∈ Icc 0 T, q (γ s) ∈ Icc 0 m)
    (hl : (γ 0).1 ≤ c.f (p,q (γ 0))) : (γ T).1 ≤ c.f (p,q (γ T)) := by
  let z := fun s => (p,(γ s).1,q (γ s))
  let y := fun s => (γ s).1 - c.f (p,q (γ s))
  have hL (s) (hs : s ∈ Icc 0 T) : ContinuousAt (fun t => c.L (z t)) s := by
    have hh := (h _ (hq s hs)).1
    have hc := (hd s hs).continuousAt
    have ht : ContinuousAt (fun t => (p,q (γ t))) s :=
      continuousAt_const.prodMk (continuous_q.continuousAt.comp hc)
    have hq' : ContinuousAt (fun t => q (γ t)) s := continuous_q.continuousAt.comp hc
    have hfc : ContinuousAt (fun t => c.f (p,q (γ t))) s :=
      ContinuousAt.comp (g := c.f) (f := fun t => (p,q (γ t))) (x := s) hh.continuousAt ht
    have hdc : ContinuousAt (fun t => lastD c.f (p,q (γ t))) s :=
      ContinuousAt.comp (g := lastD c.f) (f := fun t => (p,q (γ t))) (x := s)
        (lastD_smooth (n := 11) hh).continuousAt ht
    simp only [L,z]
    fun_prop
  have hy (s) (hs : s ∈ Icc 0 T) : HasDerivAt y (c.L (z s)*y s) s := by
    obtain ⟨hc,he⟩ := h _ (hq s hs)
    have hx := deriv_x (hd s hs)
    rw [Params.field,Y_eval] at hx
    have hv := deriv_q (B := p.B) (k := p.k) (α := p.α) (b := p.b) (δ := p.δ) (hd s hs)
    have hf : HasDerivAt (fun v => c.f (p,v)) (lastD c.f (p,q (γ s))) (q (γ s)) :=
      partial_last (n := 12) (by decide) hc
    apply (hx.sub (hf.comp s hv)).congr_deriv
    unfold X Y at he
    simp only [L,z,y]
    linear_combination -he
  have ht := ode_integrating_factor (a := fun s => c.L (z s)) (b := fun _ => 0) (y := y) hT
    (fun s hs => (hL s hs).continuousWithinAt) continuousOn_const
    (fun s hs => (hy s hs).continuousAt.continuousWithinAt)
    (fun s hs => by rw [add_zero]; exact (hy s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    T (right_mem_Icc.mpr hT)
  simp only [mul_zero,intervalIntegral.integral_zero,add_zero] at ht
  exact sub_nonpos.mp (ht.trans_le
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hl)))

lemma wall_cross {p : Params} {Γ : Orbit} {m : ℝ} {z : Plane}
    (h : c.Wall p m) (hm : 0 < m) (hb : c.f (p,m)*m+p.δ < 0)
    (hΓ : IsPeriodicOrbit p.field Γ) (hz : z ∈ Γ) (hq : q z < m) (hh : Above Γ m) :
    c.f (p,q z) < z.1 := by
  obtain ⟨γ,S,hs,hγ⟩ := exists_isMinimalPeriodParam hΓ z hz
  obtain ⟨w,hw,hw'⟩ := hh
  have hp := hΓ.q_pos_of_high ⟨w,hw,hm.trans hw'⟩
  obtain ⟨t,ht,hwt⟩ := hγ.cover hw
  obtain ⟨T,hT,he,hl,hd⟩ := first_ascent (q := fun s => q (γ s))
    (continuous_q.comp hγ.continuous) ht.1 (by rwa [hs]) (by rwa [hwt])
  by_contra! h'
  have hx := c.left_stays h hT.le (fun s _ => hγ.2.1 s)
    (fun s hst => ⟨(hp _ (hγ.mem s)).le,hl s hst⟩) (by rwa [hs])
  have hv := hd _ (deriv_q (B := p.B) (k := p.k) (α := p.α) (b := p.b) (δ := p.δ)
    (hγ.2.1 T))
  rw [he] at hx hv
  exact hb.not_ge (hv.trans (add_le_add_left (mul_le_mul_of_nonneg_right hx hm.le) _))

end Curves
end CrossZero.Saddle
