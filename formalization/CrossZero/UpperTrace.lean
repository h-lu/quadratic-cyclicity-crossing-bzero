module

public import CrossZero.UpperFootSmooth

@[expose] public section

/-! A nonsingular formula for the height along the limiting orbit.
An exponential primitive avoids division by K, including at K=0. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CrossZero.UpperArc
open Saddle
variable {a k e T s : ℝ}

def drop (k u : ℝ) := ∫ t in (0:ℝ)..u, Real.exp (-k*t)
def level (k T u : ℝ) := T - base k T * drop k u
def height (a k T s : ℝ) := level k T (I a k s)

lemma drop_c (k u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun x : Plane => drop x.1 x.2) (k,u) := by
  apply primitive_local (g := fun x : Plane => Real.exp (-x.1*x.2))
  intro s _
  fun_prop

lemma drop_deriv (k u : ℝ) : HasDerivAt (drop k) (Real.exp (-k*u)) u := by
  have hc : Continuous (fun t : ℝ => Real.exp (-k*t)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma drop_mono (k : ℝ) : StrictMono (drop k) :=
  strictMono_of_deriv_pos fun u => by rw [(drop_deriv k u).deriv];exact Real.exp_pos _

lemma drop_eq (k u : ℝ) : -k*drop k u = Real.exp (-k*u)-1 := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.exp (-k*s)) (-k*Real.exp (-k*t)) t :=
    (((hasDerivAt_id' _).const_mul (-k)).exp).congr_deriv (by ring)
  have hc : Continuous (fun t => -k*Real.exp (-k*t)) := by fun_prop
  rw [drop,← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable _ _),mul_zero,Real.exp_zero]

lemma base_level (k T u : ℝ) : base k (level k T u) = base k T * Real.exp (-k*u) := by
  unfold level base
  linear_combination (1+k*T)*drop_eq k u

lemma Regular.log_base (h : Regular k T) : k*E k T = Real.log (base k T) := by
  have hd (u) (hu : u ∈ uIcc 0 T) :
      HasDerivAt (fun s => Real.log (base k s)) (k*(1/base k u)) u := by
    rw [uIcc_of_le h.1.le] at hu
    have hp := (h.below hu).ne'
    refine (((((hasDerivAt_id' u).const_mul k).const_add 1).log hp)).congr_deriv ?_
    rw [base,mul_one,mul_one_div]
  have hc : ContinuousOn (fun t => k*(1/base k t)) (Icc (0:ℝ) T) :=
    continuousOn_const.mul (continuousOn_const.div (base_c k).continuousOn
      (fun _ hu => (h.below hu).ne'))
  rw [E,← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc h.1.le),base_zero,Real.log_one,_root_.sub_zero]

lemma Regular.level_end (h : Regular k T) : level k T (E k T) = 0 := by
  by_cases hk : k = 0
  · subst k
    simp [level,base,E,drop]
  have hh := base_level k T (E k T)
  rw [neg_mul,h.log_base,Real.exp_neg,Real.exp_log h.2,mul_inv_cancel₀ h.2.ne'] at hh
  unfold base at hh
  exact (mul_eq_zero.mp (by linarith : k*level k T (E k T) = 0)).resolve_left hk

lemma Regular.level_anti (h : Regular k T) : StrictAnti (level k T) :=
  fun _ _ hh => sub_lt_sub_left (mul_lt_mul_of_pos_left (drop_mono k hh) h.2) _

lemma Regular.height_pos (h : Regular k T) (a : ℝ) (hs : s ∈ Ico (0:ℝ) (root a k (E k T))) :
    0 < height a k T s := by
  obtain ⟨hc,he⟩ := root_spec a k h.E_pos
  have hh := hc.mono (Ico_subset_Icc_self hs) (right_mem_Icc.mpr hc.1) hs.2
  rw [he] at hh
  exact h.level_end.symm.trans_lt (h.level_anti hh)

lemma Regular.base_height (h : Regular k T) (a s : ℝ) : 0 < base k (height a k T s) := by
  rw [height,base_level]
  exact mul_pos h.2 (Real.exp_pos _)

@[simp] lemma height_zero (a k T : ℝ) : height a k T 0 = T := by simp [height,level,drop]

lemma Regular.height_end (h : Regular k T) (a : ℝ) : height a k T (root a k (E k T)) = 0 := by
  rw [height,(root_spec a k h.E_pos).2,h.level_end]

lemma Clear.height_deriv (h : Clear a k s) (T : ℝ) :
    HasDerivAt (height a k T) (-s*base k (height a k T s)/D a k s) s := by
  have hd := (((drop_deriv k _).comp s h.I_deriv).const_mul (base k T)).const_sub T
  refine hd.congr_deriv ?_
  rw [height,base_level,time]
  ring

end CrossZero.UpperArc
