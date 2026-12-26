module

public import CrossZero.CountedRolle

@[expose] public section

/-! Excluding a real eigendirection inside a periodic orbit.
For a quadratic field the normal component on such a line has constant
sign. An integrating factor also handles the invariant-line case. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

lemma periodic_one_side {f g u : ℝ → ℝ} {T c : ℝ}
    (hT : 0 < T) (hp : Function.Periodic f T) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t * f t + c * (u t)^2) t) :
    ¬ ((∃ t, f t < 0) ∧ ∃ t, 0 < f t) := by
  rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
  let w := fun t => Real.exp (-(∫ r in (0:ℝ)..t, g r))
  have hw (t) : 0 < w t := Real.exp_pos _
  have hd' (t) : HasDerivAt (fun r => w r * f r) (w t * c * u t ^ 2) t := by
    have he := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).neg.exp
    refine (he.mul (hd t)).congr_deriv ?_
    simp only [w,Pi.neg_apply]
    ring
  rcases le_total 0 c with h|h
  · have hm := monotone_of_hasDerivAt_nonneg hd' fun r =>
      mul_nonneg (mul_nonneg (hw r).le h) (sq_nonneg _)
    obtain ⟨s',hs',he⟩ := hp.exists_mem_Ico hT s t
    have hneg := mul_neg_of_pos_of_neg (hw s') (he.symm.trans_lt hs)
    exact hneg.not_ge ((mul_pos (hw t) ht).le.trans (hm hs'.1))
  · have hm := antitone_of_hasDerivAt_nonpos hd' fun r =>
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hw r).le h) (sq_nonneg _)
    obtain ⟨t',ht',he⟩ := hp.exists_mem_Ico hT t s
    have hpos := mul_pos (hw t') (ht.trans_eq he)
    exact hpos.not_ge ((hm ht'.1).trans (mul_neg_of_pos_of_neg (hw s) hs).le)

namespace Params

def line (z : Plane) (r : ℝ) (w : Plane) := w.2-z.2-r*(w.1-z.1)

def normalSlope (p : Params) (z : Plane) (r : ℝ) :=
  q z + z.1*r - r*(2*p.B*z.1+p.b+p.α*q z) + r^2*(1+2*p.k*q z-p.α*z.1)

def lineFactor (p : Params) (z : Plane) (r : ℝ) (w : Plane) :=
  w.1 + r*(1 + p.k*(q w+q z+r*(w.1-z.1)) - p.α*w.1)

def lineBend (p : Params) (r : ℝ) := r*(1-p.B-p.α*r+p.k*r^2)

lemma normal_eq (p : Params) (z w : Plane) (r : ℝ) :
    (p.field.eval w).2 - r*(p.field.eval w).1 =
      (p.field.eval z).2 - r*(p.field.eval z).1 + p.normalSlope z r * (w.1-z.1) +
        p.lineFactor z r w * line z r w + p.lineBend r * (w.1-z.1)^2 := by
  rw [field,Y_eval,Y_eval]
  simp only [normalSlope,lineFactor,line,lineBend,q]
  ring

theorem no_real_line {p : Params} {Γ : Orbit} (hΓ : IsPeriodicOrbit p.field Γ)
    {z : Plane} (hz : z ∈ filling Γ) (he : p.field.eval z = 0)
    {r : ℝ} (hr : r ≠ 0) : p.normalSlope z r ≠ 0 := by
  intro hn
  obtain ⟨u,hu,w,hw,eu,ew,hl,hr'⟩ := hz
  have hne : z ∉ Γ := fun h => periodicOrbit_eval_ne_zero hΓ _ h he
  have hu' := hl.lt_of_ne fun e => hne (Prod.ext e (add_left_cancel eu) ▸ hu)
  have hw' := hr'.lt_of_ne fun e => hne (Prod.ext e.symm (add_left_cancel ew) ▸ hw)
  have hn₁ : line z r u = -r * (u.1-z.1) := by
    unfold line
    rw [show u.2 = z.2 from add_left_cancel eu]
    ring
  have hn₂ : line z r w = -r * (w.1-z.1) := by
    unfold line
    rw [show w.2 = z.2 from add_left_cancel ew]
    ring
  obtain ⟨γ,T,hT,hd,hper,hΓ',_⟩ := hΓ
  rw [hΓ'] at hu hw
  obtain ⟨s,rfl⟩ := hu
  obtain ⟨t,rfl⟩ := hw
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg : Continuous (fun t => p.lineFactor z r (γ t)) := by
    unfold lineFactor
    fun_prop
  have hd' (t) : HasDerivAt (fun s => line z r (γ s))
      (p.lineFactor z r (γ t) * line z r (γ t) + p.lineBend r * ((γ t).1-z.1)^2) t := by
    have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    refine ((hy.sub_const z.2).sub (((deriv_x (hd t)).sub_const z.1).const_mul r)).congr_deriv ?_
    change (p.field.eval (γ t)).2 - r*(p.field.eval (γ t)).1 = _
    rw [normal_eq p z,he,hn]
    simp
  apply periodic_one_side (f := fun t => line z r (γ t)) (u := fun t => (γ t).1-z.1)
    hT (fun t => congrArg _ (hper t)) hg hd'
  rcases hr.lt_or_gt with h|h
  · exact ⟨⟨s,hn₁.trans_lt (mul_neg_of_pos_of_neg (neg_pos.mpr h) (sub_neg.mpr hu'))⟩,
      ⟨t,(mul_pos (neg_pos.mpr h) (sub_pos.mpr hw')).trans_eq hn₂.symm⟩⟩
  · exact ⟨⟨t,hn₂.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos h) (sub_pos.mpr hw'))⟩,
      ⟨s,(mul_pos_of_neg_of_neg (neg_neg_of_pos h) (sub_neg.mpr hu')).trans_eq hn₁.symm⟩⟩

end Params
end CrossZero
