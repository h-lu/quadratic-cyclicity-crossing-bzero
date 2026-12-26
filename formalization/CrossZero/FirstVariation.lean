module

public import CrossZero.MovingSegment

@[expose] public section

/-! A first-order comparison for a compact flight, with both
endpoints and its time allowed to move. The residual need only
vanish *along* the unperturbed flight. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

theorem Segment.flat_change {X : ℝ → QuadField} {z w : ℝ → Plane} {T : ℝ → ℝ}
    {γ : ℝ → Plane} {W R : ℝ → Plane → ℝ} {U : Plane → Prop}
    (h : Segment (X 0) γ (T 0)) (hz : γ 0 = z 0) (ht : 0 < T 0)
    (hX : ContinuousAt X 0) (h₀ : ContinuousAt z 0) (hT : ContinuousAt T 0)
    (hh : ∀ᶠ a in 𝓝 (0:ℝ), ∃ η : ℝ → Plane, Segment (X a) η (T a) ∧ η 0 = z a ∧ η (T a) = w a)
    (hu : ∀ t ∈ Icc 0 (T 0), ∀ᶠ v : Plane in 𝓝 (γ t), U v)
    (hr : ∀ t ∈ Icc 0 (T 0),
      Tendsto (fun v : ℝ × Plane => R v.1 v.2) (𝓝 (0,γ t)) (𝓝 0))
    (hd : ∀ (a : ℝ) (η : ℝ → Plane) (t : ℝ), HasDerivAt η ((X a).eval (η t)) t →
      U (η t) → HasDerivAt (W a ∘ η) (a * R a (η t)) t) :
    HasDerivAt (fun a => W a (w a) - W a (z a)) 0 0 := by
  have hchange (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ a in 𝓝 (0:ℝ), ∃ r : ℝ, |r| < ε ∧ W a (w a) - W a (z a) = a*r := by
    let e := ε/(T 0+1)
    have he : 0 < e := by unfold e; positivity
    have hp (t) (ht' : t ∈ Icc 0 (T 0)) :
        ∀ᶠ v : ℝ × Plane in 𝓝 (0,γ t), U v.2 ∧ |R v.1 v.2| < e := by
      refine (continuousAt_snd.eventually (hu t ht')).and ?_
      simpa only [mem_ball,Real.dist_eq,sub_zero] using
        (hr t ht').eventually (ball_mem_nhds _ he)
    have ha := h.along hz ht hX h₀ hT (P := fun a p => U p ∧ |R a p| < e) hp
    filter_upwards [hh,ha,hT.eventually (Ioo_mem_nhds ht (lt_add_one _))] with a hh' ha' ht'
    obtain ⟨η,hη,hz',hw'⟩ := hh'
    have hc (t) (hs : t ∈ Icc 0 (T a)) := hd a η t (hη t hs) (ha' η hη hz' t hs).1
    obtain ⟨t,hs,hs'⟩ := exists_hasDerivAt_eq_slope (W a ∘ η) (fun t => a * R a (η t))
      ht'.1 (fun t h' => (hc t h').continuousAt.continuousWithinAt)
      (fun t h' => hc t (Ioo_subset_Icc_self h'))
    simp only [Function.comp_apply,hw',hz',sub_zero] at hs'
    have hu' := (ha' η hη hz' t (Ioo_subset_Icc_self hs)).2
    refine ⟨R a (η t) * T a,?_,?_⟩
    · rw [abs_mul,abs_of_pos ht'.1]
      exact (mul_lt_mul_of_pos_right hu' ht'.1).trans_le
        ((mul_le_mul_of_nonneg_left ht'.2.le he.le).trans_eq (div_mul_cancel₀ ε (by linarith)))
    · rw [← mul_assoc,hs',div_mul_cancel₀ _ ht'.1.ne']
  obtain ⟨r,_,hzero⟩ := (hchange 1 one_pos).self_of_nhds
  rw [zero_mul] at hzero
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(hchange ε hε).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a ha hne
  obtain ⟨r,hr',he⟩ := ha
  change a ≠ 0 at hne
  rw [slope_def_field,hzero,he,sub_zero,sub_zero,mul_div_cancel_left₀ _ hne,Real.dist_eq,sub_zero]
  exact hr'

end CrossZero
