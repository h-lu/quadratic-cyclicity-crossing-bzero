module

public import CrossZero.DistanceEdges

@[expose] public section

/-! The exact great-circle distance on a meridian. A unit vector is
specified by its horizontal and vertical components in the plane. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Real
def unit (w : Plane) := w.1^2+w.2^2 = 1
def ray (w : Plane) (u : ℝ) : Plane := (w.1/u,w.2/u)
def point (w : Plane) (u : ℝ) := poincareEmbed (ray w u)

variable {w z : Plane} {u v d : ℝ}

lemma unit_bounds (hw : unit w) : |w.1| ≤ 1 ∧ |w.2| ≤ 1 := by
  unfold unit at hw
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

lemma polar (hz : z ≠ 0) : ∃ w : Plane, unit w ∧ ∃ u > 0, z = ray w u := by
  have hp : 0 < z.1^2+z.2^2 := by
    by_contra! he
    exact hz (Prod.ext (show z.1 = 0 by nlinarith) (show z.2 = 0 by nlinarith))
  let r := √(z.1^2+z.2^2)
  have hr : 0 < r := sqrt_pos.mpr hp
  refine ⟨(z.1/r,z.2/r),?_,1/r,by positivity,?_⟩
  · change (z.1/r)^2+(z.2/r)^2 = 1
    rw [div_pow,div_pow,← add_div,show r^2 = _ from sq_sqrt hp.le,div_self hp.ne']
  ext <;> simp [ray,hr.ne']

lemma meridian_val (hw : unit w) (hu : 0 < u) :
    (point w u).val = vec3 (w.1 / √(1+u^2)) (w.2 / √(1+u^2)) (u / √(1+u^2)) := by
  have he : 1 + (w.1/u)^2 + (w.2/u)^2 = (1+u^2)/u^2 := by
    unfold unit at hw
    field_simp
    linarith
  simp only [point,ray,poincareEmbed,he,Real.sqrt_div' _ (sq_nonneg _),sqrt_sq hu.le]
  congr 1 <;> field_simp

theorem meridian_dist (hw : unit w) (hu : 0 < u) (hv : 0 < v) :
    dist (point w u) (point w v) = |arctan u - arctan v| := by
  have hh : |arctan u - arctan v| ≤ π := by
    rw [abs_le]
    constructor <;> linarith [arctan_lt_pi_div_two u,arctan_lt_pi_div_two v,
      neg_pi_div_two_lt_arctan u,neg_pi_div_two_lt_arctan v]
  rw [PoincareDisc.dist_eq_arccos,meridian_val hw hu,meridian_val hw hv,inner_vec3]
  apply Eq.trans _ (arccos_cos (abs_nonneg _) hh)
  congr 1
  rw [cos_abs,cos_sub,cos_arctan,cos_arctan,sin_arctan,sin_arctan,
    vec3_0,vec3_0,vec3_1,vec3_1,vec3_2,vec3_2]
  field_simp
  exact (show w.1^2+w.2^2 = 1 from hw) ▸ (by ring)

lemma meridian_le (hw : unit w) (hu : 0 < u) (hv : 0 < v) :
    dist (point w u) (point w v) ≤ |u-v| := by
  have he : u * -v < 1 := by nlinarith
  rw [meridian_dist hw hu hv,sub_eq_add_neg,← arctan_neg,arctan_add he]
  refine Real.abs_arctan_le_abs.trans ?_
  have hd : 1 ≤ 1-u * -v := by nlinarith
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hd)]
  exact div_le_self (abs_nonneg _) hd

end CrossZero.Distance
