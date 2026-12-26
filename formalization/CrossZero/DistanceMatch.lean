module

public import CrossZero.DistanceRays

@[expose] public section

/-! Pair points in both directions on the same meridian. When v=1
the resulting upper bound for the two boundaries is exactly D. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Real

def error (d v : ℝ) := d + (d - v*d) + (A d - A (v*d))
def bound (d v : ℝ) := d^2 + error d v

variable {w : Plane} {d v : ℝ}

lemma A_mono (hd : 0 < d) (hv : v ∈ Ioc (0:ℝ) 1) : A (v*d) ≤ A d := by
  have he := mul_le_of_le_one_left hd.le hv.2
  have hp := mul_pos hv.1 hd
  exact sqrt_le_sqrt (mul_le_mul he (add_le_add_right he _) (by positivity) hd.le)

lemma error_nonneg (hd : 0 < d) (hv : v ∈ Ioc (0:ℝ) 1) : 0 ≤ error d v :=
  add_nonneg (add_nonneg hd.le (sub_nonneg.mpr (mul_le_of_le_one_left hd.le hv.2)))
    (sub_nonneg.mpr (A_mono hd hv))

lemma chain_minus_tri (hd : 0 < d) (w : Plane) :
    |chainRadius d w - triRadius d w| ≤ d := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hd.le) ?_)
  rw [arcRadius,lineRadius,add_sub_add_left_eq_sub,abs_of_nonneg (sub_nonneg.mpr
    (root_bounds hd w).1)]
  linarith [(root_bounds hd w).2]

lemma tri_change (hd : 0 < d) (hv : v ∈ Ioc (0:ℝ) 1) (hw : unit w) :
    |triRadius d w - triRadius (v*d) w| ≤ (d-v*d)+(A d-A (v*d)) := by
  have ht := mul_le_of_le_one_left hd.le hv.2
  have hn := A_mono hd hv
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self,abs_zero]; linarith) ?_)
  rw [lineRadius,lineRadius,show d*w.2+A d*|w.1|-(v*d*w.2+A (v*d)*|w.1|) =
    (d-v*d)*w.2+(A d-A (v*d))*|w.1| by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht) (unit_bounds hw).2
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hn),abs_abs]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hn) (unit_bounds hw).1

lemma match_bound (hd : 0 < d) (hv : v ∈ Ioc (0:ℝ) 1) (hw : unit w) :
    dist (point w (chainRadius d w)) (point w (triRadius (v*d) w)) ≤ error d v := by
  refine (meridian_le hw (chain_pos hw hd) (tri_pos hw (mul_pos hv.1 hd))).trans ?_
  exact (abs_sub_le _ (triRadius d w) _).trans ((add_le_add (chain_minus_tri hd w)
    (tri_change hd hv hw)).trans_eq (add_assoc _ _ _).symm)

theorem compare_boundaries (hd : 0 < d) (hv : v ∈ Ioc (0:ℝ) 1) :
    hausdorffDist (chain d) (triangle (v*d)) ≤ error d v := by
  refine hausdorffDist_le_of_mem_dist (error_nonneg hd hv) ?_ ?_
  · intro P h
    obtain ⟨w,hw,rfl⟩ := chain_cover hd h
    exact ⟨_,tri_meet hw (mul_pos hv.1 hd),match_bound hd hv hw⟩
  intro P h
  obtain ⟨w,hw,rfl⟩ := tri_cover h
  exact ⟨_,chain_meet hw hd,(dist_comm _ _).trans_le (match_bound hd hv hw)⟩

@[simp] lemma error_one (d : ℝ) : error d 1 = d := by simp [error]

lemma linear_bound (hd : 0 < d) : hausdorffDist (chain d) (triangle d) ≤ d := by
  simpa using compare_boundaries hd (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩)

lemma triangle_nonempty (hd : 0 < d) : (triangle d).Nonempty :=
  ⟨_,tri_meet (show unit (1,0) by norm_num [unit]) hd⟩

end CrossZero.Distance
