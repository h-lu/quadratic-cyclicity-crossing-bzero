module

public import CrossZero.PolePair

@[expose] public section

/-! Speed and curvature of the ramified angular leg. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}

def clock (J : ℕ) (t : ℝ) := t/(J:ℝ)
def height (c : ℝ) (J : ℕ) (x : Family) := top c (turnY J x)

namespace Shot
variable (f : Shot w c v a l J)

def L (x : Family) := f.f.star x.1 + f.u.weight J x*f.f.A x
def U (x : Family) := (f.u.expo x.1*f.f.A x+x.2/J*lastD f.f.A x)/f.L x
def speed (x : Family) := f.u.weight J x*f.U x
def entry (x : Family) : Foot := (x.1,f.L x)
def tail (x : Family) := w.tail c (fixedV v) (f.entry x)
def openAt (x : Family) := allowed b c x.1 (x.1.m*f.L x) 1

lemma L_c : ContDiffAt ℝ 8 f.L (ref a,0) :=
  ((f.f.star_c.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)).comp _ (f := @Prod.fst Settings ℝ)
    contDiffAt_fst).add ((Branch.weight_c f.order).1.mul f.f.smooth)

lemma L₀ : f.L (ref a,0) = l := by
  rw [L,(Branch.weight_c f.order).2,zero_mul,add_zero,f.f.star0]

lemma Lp : 0 < f.L (ref a,0) := f.L₀.trans_gt f.e.ray.pos

lemma U_c : ContDiffAt ℝ 7 f.U (ref a,0) := by
  have he := (f.u.expo_c.of_le (by norm_num : (7:ℕ∞ω) ≤ 15)).comp
    (ref a,0) (f := @Prod.fst Settings ℝ) contDiffAt_fst
  exact ((he.mul (f.f.smooth.of_le (by norm_num))).add
    ((contDiffAt_snd.div_const _).mul (lastD_smooth (n := 7) f.f.smooth))).div
      (f.L_c.of_le (by norm_num)) f.Lp.ne'

lemma Up : 0 < f.U (ref a,0) := by
  simp only [U,zero_div,zero_mul,add_zero,f.u.expo0]
  exact div_pos (mul_pos f.e.ray.exponent f.f.positive) f.Lp

lemma entry₀ : f.entry (ref a,0) = (ref a,l) := Prod.ext rfl f.L₀
lemma entry_c : ContDiffAt ℝ 8 f.entry (ref a,0) := contDiffAt_fst.prodMk f.L_c

lemma weight_pos (ht : 0 < x.2) : 0 < f.u.weight J x := by
  rw [Branch.weight,max_eq_left ht.le]
  exact rpow_pos_of_pos ht _

lemma motion (ht : 0 < x.2) (h : ContDiffAt ℝ 8 f.f.A x) (hp : 0 < f.L x) :
    HasDerivAt (fun t => f.L (x.1,t)) (f.L x*f.speed x*(J:ℝ)/x.2) x.2 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  have hw := Real.hasDerivAt_rpow_const (p := (J:ℝ)*f.u.expo x.1) (Or.inl ht.ne')
  have hs := (hw.mul (lastD_eq (n := 7) h)).const_add (f.f.star x.1)
  apply (hs.congr_deriv _).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds ht] with t ht'
    simp only [L,Branch.weight,max_eq_left (le_of_lt ht'),Pi.mul_apply]
  rw [Real.rpow_sub_one ht.ne',speed,U,Branch.weight,max_eq_left ht.le]
  field_simp

def logUnit (x : Family) := log (f.U x)
def increment (x : Family) := x.2/(J:ℝ)*lastD f.logUnit x
def change (x : Family) := f.u.expo x.1 + f.increment x
lemma logUnit_c : ContDiffAt ℝ 7 f.logUnit (ref a,0) := f.U_c.log f.Up.ne'
lemma increment_c : ContDiffAt ℝ 6 f.increment (ref a,0) :=
  (contDiffAt_snd.div_const _).mul (lastD_smooth (n := 6) f.logUnit_c)
lemma change_c : ContDiffAt ℝ 6 f.change (ref a,0) :=
  by
    have hh : ContDiffAt ℝ 6 (fun x : Family => f.u.expo x.1) (ref a,0) :=
      (f.u.expo_c.of_le (by norm_num : (6:ℕ∞ω) ≤ 15)).comp (ref a,0)
        (f := @Prod.fst Settings ℝ) contDiffAt_fst
    exact hh.add f.increment_c

@[simp] lemma change_zero (p : Settings) : f.change (p,0) = f.u.expo p := by simp [change,increment]


lemma gate : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    Gate w c v x.1 (height c J x) (f.L x) := by
  have he := f.entry_c.continuousAt.tendsto
  rw [f.entry₀] at he
  filter_upwards [he.eventually (f.station.near f.e.ray.pos.le),
    f.L_c.continuousAt.eventually (lt_mem_nhds f.Lp),f.f.flight] with x hx hp hh hm hs
  exact hx hm hp _ (hh hm hs)

lemma moving : ∀ᶠ x in 𝓝 (tip a), 0 < x.2 →
    Motion (clock J) (fun t => f.L (x.1,t)) (fun t => f.speed (x.1,t)) x.2 ∧
      HasDerivAt (fun t => log (f.speed (x.1,t))) (f.change x/clock J x.2) x.2 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  filter_upwards [f.f.smooth.eventually (by simp),f.logUnit_c.eventually (by simp),
    f.L_c.continuousAt.eventually (lt_mem_nhds f.Lp),f.U_c.continuousAt.eventually (lt_mem_nhds f.Up),
    f.U_c.eventually (by simp)] with x ha hl hp hu hc hs
  refine ⟨⟨div_pos hs hj,mul_pos (f.weight_pos hs) hu,?_⟩,?_⟩
  · exact (f.motion hs ha hp).congr_deriv (by rw [clock];field_simp)
  have hd := ((Real.hasDerivAt_log hs.ne').const_mul ((J:ℝ)*f.u.expo x.1)).add (lastD_eq (n := 6) hl)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Shot.change,increment,clock]
    field_simp
  have he := hc.continuousAt.comp (f := fun t => (x.1,t)) (x := x.2)
    (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [lt_mem_nhds hs,he.eventually (lt_mem_nhds hu)] with t ht hv
  change 0 < f.U (x.1,t) at hv
  rw [speed,Branch.weight,max_eq_left (le_of_lt ht),log_mul (rpow_pos_of_pos ht _).ne' hv.ne',
    Real.log_rpow ht]
  rfl

end Shot
end CrossZero.UpperArc.Pole
