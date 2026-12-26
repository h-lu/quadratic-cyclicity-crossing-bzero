module

public import CrossZero.EquatorGap

@[expose] public section

/-! Strict positivity of the divided angle at the equator.
The gap equation forces the derivative to be strictly negative
at a hypothetical zero, contradicting positivity for s>0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}
variable {n : ℕ} {K : Set BasePoint} {b : Chart K n} {v M : ℝ}
variable {G l r : ℝ → ℝ}

lemma eventual_right {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 t, P y := by
  filter_upwards [(eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h)).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hs
  filter_upwards [ht,Ioi_mem_nhds (show 0 < t from hs)] with y hy hy'
  exact hy hy'

lemma e_deriv (hs : 0 < s) :
    HasDerivAt (fun t => E 1 (1/t)) (-1/(s*(1+s))) s := by
  have hi : HasDerivAt (fun t => 1/t) (-1/s^2) s :=
    ((hasDerivAt_const s (1:ℝ)).div (hasDerivAt_id' s) hs.ne').congr_deriv (by simp)
  apply ((regular hs).E_deriv.comp s hi).congr_deriv
  rw [base];field_simp
  ring

def angular (s r l G : ℝ) :=
  (s*(r^2+r*l+l^2)*G-G-r^2-l^2)/(1+s)

lemma gap_deriv (hs : 0 < s) (hg : DifferentiableAt ℝ G s)
    (he : ∀ᶠ t in 𝓝 s, t*G t = gap a 1 (E 1 (1/t)))
    (hl : s*l s = foot a 1 (1/s)) (hr : s*r s = foot (-a) 1 (1/s)) :
    deriv G s = angular s (r s) (l s) (G s) := by
  have hd := (gap_ode a 1 (regular hs).E_pos).comp s (e_deriv hs)
  have hf := ((hasDerivAt_id' s).mul hg.hasDerivAt).unique (hd.congr_of_eventuallyEq he)
  change 1*G s+s*deriv G s = gapRate 1 (foot (-a) 1 (1/s)) (foot a 1 (1/s))
    (gap a 1 (E 1 (1/s)))*(-1/(s*(1+s))) at hf
  rw [← hr,← hl,← he.self_of_nhds,gapRate] at hf
  unfold angular
  field_simp at hf ⊢
  apply mul_left_cancel₀ hs.ne'
  linear_combination hf

lemma angular_pos (hc : ContDiffAt ℝ 1 G 0)
    (hl : ContinuousAt l 0) (hr : ContinuousAt r 0) (hp : 0 < l 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), s*G s = gap a 1 (E 1 (1/s)))
    (hL : ∀ᶠ s in 𝓝[>] (0:ℝ), s*l s = foot a 1 (1/s))
    (hR : ∀ᶠ s in 𝓝[>] (0:ℝ), s*r s = foot (-a) 1 (1/s)) :
    0 < G 0 := by
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < G s := by
    filter_upwards [he,self_mem_nhdsWithin] with s hs hs'
    exact pos_of_mul_pos_right (hs.trans_gt (gap_pos _ _ (regular hs').E_pos))
      (le_of_lt hs')
  have hg := hc.continuousAt
  refine (ge_of_tendsto hg.continuousWithinAt.tendsto (ht.mono fun _ h => h.le)).lt_of_ne ?_
  intro hz
  have hd : ContinuousAt (deriv G) 0 := by
    have hd : ContDiffAt ℝ 0 (fun s => fderiv ℝ G s 1) 0 :=
      (hc.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact hd.continuousAt
  have h₁ : ContinuousAt (fun s => angular s (r s) (l s) (G s)) 0 := by
    unfold angular
    fun_prop (disch := norm_num)
  have hh : deriv G 0 = angular 0 (r 0) (l 0) (G 0) := by
    apply tendsto_nhds_unique_of_eventuallyEq (hd.continuousWithinAt.tendsto (s := Ioi 0))
      h₁.continuousWithinAt.tendsto
    filter_upwards [eventual_right he,hL,hR,self_mem_nhdsWithin,
      (hc.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with s he' hl' hr' hs hd'
    exact gap_deriv hs (hd'.differentiableAt (by simp)) he' hl' hr'
  have hn : Tendsto (fun t => t⁻¹*G t) (𝓝[>] (0:ℝ)) (𝓝 (deriv G 0)) := by
    simpa only [zero_add,smul_eq_mul,← hz,_root_.sub_zero] using
      (hc.differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero_right
  have hnn : 0 ≤ deriv G 0 := by
    apply ge_of_tendsto hn
    filter_upwards [ht,self_mem_nhdsWithin] with t ht' ht''
    exact (mul_pos (inv_pos.mpr ht'') ht').le
  rw [hh,angular,← hz] at hnn
  simp only [zero_mul,add_zero,div_one] at hnn
  nlinarith [sq_nonneg (r 0)]

end CrossZero.UpperArc.Equator
