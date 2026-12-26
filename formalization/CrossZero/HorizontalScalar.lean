module

public import CrossZero.HorizontalConjugacy
public import CrossZero.ReclockInterval

@[expose] public section

/-! Solve the horizontal system on its actual physical surface, using
the strictly increasing projected abscissa as independent variable. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber
variable {c t l r v : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings}

def ray (p : Settings) (u : ℝ) : BasePoint := (p,u,p.m/(p.m+u))

@[simp] lemma ray_physical (p : Settings) (u : ℝ) : (ray p u).physical := rfl
@[simp] lemma ray_u (p : Settings) (u : ℝ) : (ray p u).u = u := rfl

lemma ray_jet (hm : 0 ≤ p.m) (ht : 0 < t) :
    HasDerivAt (ray p) (t⁻¹ • Z (ray p t)) t := by
  have h := add_pos_of_nonneg_of_pos hm ht
  have hd := (hasDerivAt_const t p.m).div ((hasDerivAt_id' t).const_add p.m) h.ne'
  refine ((hasDerivAt_const _ p).prodMk ((hasDerivAt_id' _).prodMk hd)).congr_deriv ?_
  simp only [Z,ray,BasePoint.u,BasePoint.χ,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,smul_zero,inv_mul_cancel₀ ht.ne',true_and]
  field_simp
  ring

lemma ray_bounds (hm : 0 < p.m) (ht : 0 ≤ t) : (ray p t).χ ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hm.le (add_nonneg hm.le ht),(div_le_one (add_pos_of_pos_of_nonneg hm ht)).mpr
    (le_add_of_nonneg_right ht)⟩

namespace Chart
variable (b : Chart K n)

def heightSpeed (c : ℝ) (p : Settings) (u : ℝ) := u*b.pi (c,ray p u)
def rate (c : ℝ) (p : Settings) (u : ℝ) := b.decay (c,ray p u) / b.heightSpeed c p u
def cost (c : ℝ) (p : Settings) (l u : ℝ) := ∫ s in l..u, b.rate c p s
def amplitude (c : ℝ) (p : Settings) (l v u : ℝ) := v * Real.exp (-b.cost c p l u)
def flight (c : ℝ) (p : Settings) (l v u : ℝ) : State := (c,ray p u,b.amplitude c p l v u)

@[simp] lemma cost_self (c : ℝ) (p : Settings) (l : ℝ) : b.cost c p l l = 0 := by simp [cost]
@[simp] lemma amplitude_start (c : ℝ) (p : Settings) (l v : ℝ) : b.amplitude c p l v l = v := by
  simp [amplitude]

lemma speed_c (c : ℝ) (hm : 0 ≤ p.m) (ht : 0 < t) : ContinuousAt (b.heightSpeed c p) t :=
  continuousAt_id.mul (b.pi_c.continuous.continuousAt.comp
    (continuousAt_const.prodMk (ray_jet hm ht).continuousAt))

lemma rate_c (hm : 0 ≤ p.m) (ht : 0 < t) (hs : 0 < b.heightSpeed c p t) :
    ContinuousAt (b.rate c p) t :=
  (b.decay_c.continuous.continuousAt.comp
    (continuousAt_const.prodMk (ray_jet hm ht).continuousAt)).div (b.speed_c c hm ht) hs.ne'

lemma cost_deriv (hm : 0 ≤ p.m) (hl : 0 < l) (ht : l ≤ t)
    (hs : ∀ u ∈ Icc l t, 0 < b.heightSpeed c p u) :
    HasDerivAt (b.cost c p l) (b.rate c p t) t := by
  let S := {u | 0 < u ∧ 0 < b.heightSpeed c p u}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    exact inter_mem (Ioi_mem_nhds hu.1) ((b.speed_c c hm hu.1).eventually (lt_mem_nhds hu.2))
  have hc : ContinuousOn (b.rate c p) S :=
    fun u hu => (b.rate_c hm hu.1 hu.2).continuousWithinAt
  have hi : uIcc l t ⊆ S := by
    rw [uIcc_of_le ht]
    exact fun u hu => ⟨hl.trans_le hu.1,hs _ hu⟩
  have hq := hi right_mem_uIcc
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hi).intervalIntegrable
    (hc.stronglyMeasurableAtFilter ho _ hq) (hc.continuousAt (ho.mem_nhds hq))

lemma amplitude_bounds (hv : 0 < v) (ht : l ≤ t)
    (hs : ∀ u ∈ Icc l t, 0 < b.heightSpeed c p u)
    (hd : ∀ u ∈ Icc l t, 0 < b.decay (c,ray p u)) :
    b.amplitude c p l v t ∈ Ioc (0:ℝ) v := by
  have hc : 0 ≤ b.cost c p l t :=
    intervalIntegral.integral_nonneg ht fun u hu => (div_pos (hd _ hu) (hs _ hu)).le
  exact ⟨mul_pos hv (Real.exp_pos _),mul_le_of_le_one_right hv.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc))⟩

lemma flight_deriv (hm : 0 ≤ p.m) (hl : 0 < l) (ht : l ≤ t)
    (hs : ∀ u ∈ Icc l t, 0 < b.heightSpeed c p u) (v : ℝ) :
    HasDerivAt (b.flight c p l v) ((b.heightSpeed c p t)⁻¹ • b.model (b.flight c p l v t)) t := by
  have hd := ((b.cost_deriv hm hl ht hs).neg.exp).const_mul v
  have he := (hasDerivAt_const t c).prodMk ((ray_jet hm (hl.trans_le ht)).prodMk hd)
  have hq := hs t (right_mem_Icc.mpr ht)
  have hp : b.pi (c,ray p t) ≠ 0 := right_ne_zero_of_mul hq.ne'
  refine he.congr_deriv ?_
  rw [model_eq]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · change t⁻¹ • Z (ray p t) = (b.heightSpeed c p t)⁻¹ • b.pi (c,ray p t) • Z (ray p t)
    rw [smul_smul,heightSpeed,mul_inv, mul_assoc,inv_mul_cancel₀ hp,mul_one]
  · simp only [flight,amplitude,rate,Pi.neg_apply,Prod.smul_snd,smul_eq_mul]
    ring

end Chart
end CrossZero.Horizontal
