module

public import CrossZero.DulacCertificate

@[expose] public section

/-! Two bounds for the corrected inverse integrating factor. Every
periodic image surrounding the central equilibrium has a point on the
downward vertical ray. There, q is large enough compared with the drift. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
namespace Params
variable {Γ : Orbit} {p : Params} {a : Plane}

theorem vertical_hits (h : Surrounds Γ a) :
    ∃ z ∈ Γ, z.1 = a.1 ∧ q z < q a ∧ ∃ w ∈ Γ, q a < q w := by
  let B := FourCycles.Perko.Chart.frame
  obtain ⟨r,hr,hu⟩ := B.surrounds_ray h (-1) (by norm_num)
  obtain ⟨s,hs,hv⟩ := B.surrounds_ray h 1 (by norm_num)
  refine ⟨_,hu,?_,?_,_,hv,?_⟩
  all_goals simp [B,FourCycles.Perko.Chart.frame,FourCycles.Frame.point,FourCycles.Frame.x,
    FourCycles.Frame.y,FourCycles.wedge,q,hr,hs]

lemma strip_velocity :
    ∀ᶠ p : Params in 𝓝 0, ∀ z : Plane, |z.1| ≤ 1 → q z ∈ Icc 0 1 →
      |(p.field.eval z).1| ≤ 2 := by
  let K : Set Plane := Icc (-1) 1 ×ˢ Icc (-1) 0
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have he : ∀ᶠ p : Params in 𝓝 0, ∀ z ∈ K, |(p.field.eval z).1| < 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hc := (continuousAt_quadField_eval_comp
      (field_continuous.continuousAt.comp continuousAt_fst)
      (continuousAt_snd (p := ((0:Params),z)))).fst.abs
    have hh : |((0:Params).field.eval z).1| < 2 := by
      rw [field_zero,X_B_eval]
      simp
      exact abs_lt.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
    exact hc.eventually_lt continuousAt_const hh
  filter_upwards [he] with p hp z hx hq
  exact (hp _ ⟨abs_le.mp hx,by unfold q at hq; constructor <;> linarith [hq.1,hq.2]⟩).le

def floorGauge (p : Params) (z : Plane) := 16*q z + |p.δ| * z.1^2

lemma gauge_min (h : IsPeriodicOrbit p.field Γ) {z : Plane}
    (hz : z ∈ Γ) (hm : IsMinOn p.floorGauge Γ z) :
    16 * (z.1*q z + p.δ) + |p.δ| * (2*z.1*(p.field.eval z).1) = 0 := by
  obtain ⟨γ,T,hT,hγ,_,rfl,_⟩ := h
  obtain ⟨t,rfl⟩ := hz
  have hl : IsLocalMin (p.floorGauge ∘ γ) t :=
    Eventually.of_forall fun s => hm (mem_range_self s)
  have hd := ((deriv_q (hγ t)).const_mul 16).add (((deriv_x (hγ t)).pow 2).const_mul |p.δ|)
  simpa using hl.hasDerivAt_eq_zero hd

theorem central_strip :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      (∀ z ∈ Γ, 0 < q z) → ∀ z ∈ Γ, |z.1| ≤ 1/2 → |p.δ| ≤ 32*q z := by
  filter_upwards [strip_velocity,eventually_small] with p hv hs Γ h hp z hz hx
  obtain ⟨w,hw,hm⟩ := (periodicOrbit_isCompact h).exists_isMinOn h.nonempty
    (show Continuous p.floorGauge by unfold floorGauge; fun_prop).continuousOn
  have hq := hp w hw
  have hg : |p.δ| ≤ p.floorGauge w := by
    by_contra! hh
    unfold floorGauge at hh
    have hδ : 0 < |p.δ| := by nlinarith [mul_nonneg (abs_nonneg p.δ) (sq_nonneg w.1)]
    have hu : 16*q w < |p.δ| := by
      linarith [mul_nonneg hδ.le (sq_nonneg w.1)]
    have hw' : |w.1| ≤ 1 := by
      by_contra! ha
      have hb : 1 ≤ w.1^2 := by nlinarith [sq_abs w.1]
      linarith [le_mul_of_one_le_right hδ.le hb]
    have hm' := hv w hw' ⟨hq.le,by linarith [hs.2.2.2.2]⟩
    have he : 16*p.δ = -(16*(w.1*q w) + |p.δ| *(2*w.1*(p.field.eval w).1)) := by
      linarith [gauge_min h hw hm]
    have he' := (congrArg (fun x : ℝ => |x|) he).le
    rw [abs_neg] at he'
    have ha := he'.trans (abs_add_le _ _)
    simp only [abs_mul,abs_abs,abs_of_pos hq,abs_of_pos (by norm_num : (0:ℝ)<16),
      abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
    have ha' := mul_le_mul (show 2*|w.1| ≤ 2 by linarith) hm' (abs_nonneg _) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hw' hq.le,mul_le_mul_of_nonneg_left ha' hδ.le]
  have ha := hg.trans (hm hz)
  unfold floorGauge at ha
  have hab : z.1^2 ≤ 1/2 := by nlinarith [sq_abs z.1,abs_nonneg z.1]
  linarith [mul_le_mul_of_nonneg_left hab (abs_nonneg p.δ)]

theorem central_mark :
    ∀ᶠ p : Params in 𝓝 0, |p.centralEq.1| ≤ 1/2 ∧ q p.centralEq ∈ Icc (1/2) 2 := by
  have hx := (continuous_fst.continuousAt.tendsto.comp centralEq_tendsto).abs.eventually
    (gt_mem_nhds (show |(0:Plane).1| < 1/2 by norm_num))
  have hq := (continuous_q.continuousAt.tendsto.comp centralEq_tendsto).eventually
    (Ioo_mem_nhds (show 1/2 < q 0 by norm_num [q]) (show q 0 < 2 by norm_num [q]))
  filter_upwards [hx,hq] with p h h'
  exact ⟨le_of_lt h,Ioo_subset_Icc_self h'⟩

end Params
end CrossZero
