module

public import CrossZero.AfterRadial

@[expose] public section

/-! The compact angular flight from the end of the double box
to any intermediate reciprocal angle. Both ends are above the
horizontal projection section at the limiting trajectory. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}

def run (a r : ℝ) := 1/r-(1+a)
def W (a e u : ℝ) := T a (1/u)-T a e
def track (a e u : ℝ) : Plane := (u,W a e u)
def path (a e r t : ℝ) := track a e (1+a+run a r*t)

lemma run_pos (_ha : 0 < a) (hr : r ∈ Ioo 0 (endR a)) : 0 < run a r := by
  have h := one_div_lt_one_div_of_lt hr.1 hr.2
  rw [endR,one_div_one_div] at h
  exact sub_pos.mpr h

lemma D_value (u : ℝ) : UpperArc.D (-2) 1 u = (u-1)^2 := by unfold UpperArc.D;ring

lemma D_pos (hu : 1 < u) : 0 < UpperArc.D (-2) 1 u := by
  rw [D_value]
  exact sq_pos_of_pos (sub_pos.mpr hu)

lemma W_d (a e : ℝ) (hu : 1 < u) :
    HasDerivAt (W a e) (-u*(T a e+W a e u)/UpperArc.D (-2) 1 u) u := by
  have hp := zero_lt_one.trans hu
  have hh : 1/u < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hv : HasDerivAt (fun x => 1/x) (-1/u^2) u :=
    ((hasDerivAt_const u (1:ℝ)).div (hasDerivAt_id' u) hp.ne').congr_deriv (by simp)
  refine (((T_d a hh).comp u hv).sub_const (T a e)).congr_deriv ?_
  rw [W,add_sub_cancel,T,D_value,show 1-1/u = (u-1)/u by field_simp]
  have : 0 < u-1 := sub_pos.mpr hu
  field_simp

lemma track_deriv (a e : ℝ) (hu : 1 < u) :
    HasDerivAt (track a e) (1,-u*(T a e+W a e u)/UpperArc.D (-2) 1 u) u :=
  (hasDerivAt_id' u).prodMk (W_d a e hu)

lemma path_mem (ha : 0 < a) (he : 0 ≤ e) (hr : r ∈ Ioo e (endR a)) (ht : t ∈ Icc (0:ℝ) 1) :
    1 < 1+a+run a r*t ∧ 0 < W a e (1+a+run a r*t) := by
  have hp := he.trans_lt hr.1
  have hd := run_pos ha ⟨hp,hr.2⟩
  have hu : 1 < 1+a+run a r*t := by linarith [mul_nonneg hd.le ht.1]
  have hs := zero_lt_one.trans hu
  have hv : 1+a+run a r*t ≤ 1/r := by
    have hl := mul_le_of_le_one_right hd.le ht.2
    unfold run at hl ⊢
    linarith
  have hh := one_div_le_one_div_of_le hs hv
  rw [one_div_one_div] at hh
  exact ⟨hu,sub_pos.mpr (increasing ha (hr.1.trans (hr.2.trans (end_lt ha)))
    ((div_lt_iff₀ hs).mpr (by linarith) : 1/(1+a+run a r*t) < 1) (hr.1.trans_le hh))⟩

lemma reference (c : ℝ) (ha : 0 < a) (he : 0 ≤ e) (hr : r ∈ Ioo e (endR a)) :
    Arc (Equator.flow c) (Equator.domain c) ((baseP,T a e),run a r)
      (1+a,1-T a e) (path a e r) := by
  have hs : 0 ≤ T a e := mul_nonneg he (A_pos ha (hr.1.trans (hr.2.trans (end_lt ha)))).le
  refine ⟨?_,fun t ht => ?_,fun t ht => ?_⟩
  · simp only [path,track,W,mul_zero,add_zero,show T a (1/(1+a)) = 1 from end_eq ha]
  · obtain ⟨hu,hw⟩ := path_mem ha he hr ht
    have hz : 0 < T a e+(path a e r t).2 := add_pos_of_nonneg_of_pos hs hw
    refine ⟨hz,?_,?_⟩
    · change 0 < Equator.speed c (ref (-2),T a e) (path a e r t)
      rw [Equator.speed_face _ _ _ hz]
      exact mul_pos hw (D_pos hu)
    · simpa [baseP,ref,path,track] using hw
  obtain ⟨hu,hw⟩ := path_mem ha he hr ht
  have hv : HasDerivAt (fun t => 1+a+run a r*t) (run a r) t := by
    simpa using ((hasDerivAt_id' t).const_mul (run a r)).const_add (1+a)
  refine ((track_deriv a e hu).scomp t hv).congr_deriv ?_
  change _ = run a r • Equator.step c (ref (-2),T a e) (path a e r t)
  rw [step_face _ _ _ (add_pos_of_nonneg_of_pos hs hw) hw]
  rfl

end CrossZero.UpperArc.Double.After
