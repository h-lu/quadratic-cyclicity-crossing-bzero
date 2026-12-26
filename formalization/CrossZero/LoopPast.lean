module

public import CrossZero.LoopAxis

@[expose] public section

/-! Exponential motion on the outgoing axis, in the original
field. The positive original time factor has a minimum on the
closed axis segment, including its saddle endpoint. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal Transition
variable {a c U ε : ℝ} {e : Cap c a} {p : Settings} {J : ℕ}
    {x : Family} (u : Frame e)

variable {u}

theorem AxisSafe.past (h : u.AxisSafe p U) (hc : 0 < c) (hm : 0 < p.m) (hu : 0 < U) :
    Past (p.actual c).field (u.axis p 0) (u.axis p U) (u.wing p U) := by
  let r := fun l : ℝ => c*p.m/u.duration (p,l,0)
  have hr (l) (hl : l ∈ Icc 0 U) : 0 < r l :=
    div_pos (mul_pos hc hm) (h l hl).1.2.1
  have hrc : ContinuousOn r (Icc 0 U) := fun l hl =>
    (continuousAt_const.div ((h l hl).1.2.2.1.comp (f := fun t => (p,t,(0:ℝ)))
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)))
      (h l hl).1.2.1.ne').continuousWithinAt
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hu.le) hrc
  let x := fun t => U * Real.exp t
  let z := fun t => (p,x t,(0:ℝ))
  have hx (t : ℝ) (ht : t ≤ 0) : x t ∈ Icc 0 U :=
    ⟨(mul_pos hu (Real.exp_pos _)).le,mul_le_of_le_one_right hu.le (Real.exp_le_one_iff.mpr ht)⟩
  have hd (t : ℝ) : HasDerivAt z (u.direction (z t)) t := by
    apply ((hasDerivAt_const t p).prodMk (((Real.hasDerivAt_exp t).const_mul U).prodMk
      (hasDerivAt_const t (0:ℝ)))).congr_deriv
    simp only [direction,z,x,mul_zero]
  have ht : Tendsto z atBot (𝓝 (p,0,0)) := by
    have he : Tendsto x atBot (𝓝 0) := by
      simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul U
    exact tendsto_const_nhds.prodMk_nhds (he.prodMk_nhds tendsto_const_nhds)
  have h₀ : u.axis p (x 0) = u.axis p U := by simp [x]
  have he : u.wing p U = insert (u.axis p 0) ((fun t => u.axis p (x t)) '' Iic 0) := by
    ext w
    constructor
    · rintro ⟨s,hs,rfl⟩
      rcases hs.1.eq_or_lt with rfl|hs'
      · exact Or.inl rfl
      have hp := div_pos hs' hu
      exact Or.inr ⟨Real.log (s/U),Real.log_nonpos hp.le ((div_le_one hu).mpr hs.2),
        by simp only [x,Real.exp_log hp,mul_div_cancel₀ _ hu.ne']⟩
    rintro (rfl|⟨t,ht',rfl⟩)
    · exact ⟨_,left_mem_Icc.mpr hu.le,rfl⟩
    exact ⟨_,hx t ht',rfl⟩
  rw [← h₀,he]
  exact past_clock (γ := fun t => u.axis p (x t)) (a := r ∘ x)
    (hr _ hl) (fun t ht' => hmin (hx t ht'))
    (hrc.comp (by unfold x;fun_prop) (fun t => hx t))
    (fun t ht' => ((h _ (hx t ht')).1.2.2.2 hm).along (γ := z) (hd t))
    (((h 0 (left_mem_Icc.mpr hu.le)).2.2 hm).tendsto.comp ht)

end CrossZero.UpperArc.Peak.Frame
