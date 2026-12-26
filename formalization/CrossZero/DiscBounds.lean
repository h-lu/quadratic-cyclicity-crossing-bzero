module

public import CrossZero.Sweep

@[expose] public section

/-! Elementary angular bounds in the actual spherical metric. -/

noncomputable section
open Filter Set Topology Metric
namespace CrossZero

variable {x y R L X Y : ℝ} {u : PoincareDisc}

lemma dist_lift (u : PoincareDisc) (x y : ℝ) (hL : 0 < L) :
    dist u (poincareEmbed (x,y)) ≤
      Real.pi * ‖vec3 (x/L) (y/L) (1/L) - u.val‖ := by
  have hw : vec3 (x/L) (y/L) (1/L) ≠ 0 := by
    intro h
    have he : 1/L = 0 := congrArg (fun v : Vec3 => v 2) h
    exact (one_div_pos.mpr hL).ne' he
  have hw₂ : 0 ≤ (vec3 (x/L) (y/L) (1/L)) 2 := (one_div_pos.mpr hL).le
  simpa only [normalizeDisc_poincareEmbed_pre hL] using dist_normalizeDisc_le (u := u) hw hw₂

lemma dist_line (z : Plane) :
    dist (poincareEmbed (z.1,-1)) (poincareEmbed z) ≤ Real.pi * |q z| := by
  let r := Real.sqrt (1 + z.1^2 + (-1:ℝ)^2)
  have hr : 1 ≤ r := (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg z.1])
  have hr' : 0 < r := zero_lt_one.trans_le hr
  refine (dist_lift _ z.1 z.2 hr').trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  change ‖vec3 (z.1/r) (z.2/r) (1/r) - vec3 (z.1/r) (-1/r) (1/r)‖ ≤ _
  rw [norm_vec3_sub,sub_self,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,
    ← sub_div,Real.sqrt_sq_eq_abs,abs_div,abs_of_pos hr',sub_neg_eq_add,add_comm z.2]
  exact div_le_self (abs_nonneg _) hr

/-- An upper direction as a point of the equator. -/
def direction (h : X^2 + Y^2 = 1) : PoincareDisc where
  val := vec3 X Y 0
  norm_eq := by rw [norm_vec3,h]; norm_num
  third_nonneg := le_rfl

lemma mem_direction (h : X^2 + Y^2 = 1) (hy : 0 ≤ Y) :
    direction h ∈ equatorPos := ⟨rfl,hy⟩

lemma direction_eq (hu : u ∈ equatorPos) :
    u.val = vec3 (u.val 0) (u.val 1) 0 ∧ u.val 0 ^ 2 + u.val 1 ^ 2 = 1 := by
  refine ⟨(vec3_eq_iff _ _ _ _).mpr ⟨rfl,rfl,hu.1⟩,?_⟩
  simpa [hu.1,u.norm_eq] using (vec3_norm_sq u.val).symm

lemma dist_ray (hu : u.val = vec3 X Y 0) (hL : 0 < L) :
    dist u (poincareEmbed (L*X,L*Y)) ≤ Real.pi * (1/L) := by
  refine (dist_lift _ _ _ hL).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  rw [hu,mul_div_cancel_left₀ _ hL.ne',mul_div_cancel_left₀ _ hL.ne',norm_vec3_sub,
      sub_self,sub_self,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_add,zero_add,
      Real.sqrt_sq_eq_abs,abs_of_pos (one_div_pos.mpr hL)]

lemma dist_horizontal (hu : u.val = vec3 X 0 0) (hL : 0 < L) (hy : |y| ≤ 1) :
    dist u (poincareEmbed (L*X,y)) ≤ Real.pi * (2/L) := by
  refine (dist_lift _ _ _ hL).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  rw [hu,mul_div_cancel_left₀ _ hL.ne',norm_vec3_sub,sub_self,sub_zero,sub_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [div_pow,div_pow,div_pow,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [(sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hy,sq_abs y]

lemma horizontal_approx (hR : 0 < R) (hx : R ≤ |x|) (hy : |y| ≤ 1) :
    ∃ u ∈ equatorPos, dist u (poincareEmbed (x,y)) ≤ Real.pi * (2/R) := by
  rcases le_abs.mp hx with h|h
  · refine ⟨horizPos,⟨rfl,le_rfl⟩,?_⟩
    simpa only [mul_one] using
      (dist_horizontal (u := horizPos) (X := 1) rfl (hR.trans_le h) hy).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hR h) Real.pi_pos.le)
  · refine ⟨horizNeg,⟨rfl,le_rfl⟩,?_⟩
    simpa only [mul_neg_one,neg_neg] using
      (dist_horizontal (u := horizNeg) (X := -1) rfl (hR.trans_le h) hy).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hR h) Real.pi_pos.le)

lemma upper_approx (hR : 0 < R) (hy : 0 ≤ y) (hn : (R/2)^2 ≤ x^2 + y^2) :
    ∃ u ∈ equatorPos, dist u (poincareEmbed (x,y)) ≤ Real.pi * (2/R) := by
  let r := Real.sqrt (x^2 + y^2)
  have hr : R/2 ≤ r := (Real.le_sqrt (by positivity) (by positivity)).mpr hn
  have hr' : 0 < r := (half_pos hR).trans_le hr
  have hr2 : r^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  have h : (x/r)^2 + (y/r)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,← hr2,div_self (by positivity)]
  refine ⟨direction h,mem_direction h (div_nonneg hy hr'.le),?_⟩
  have hb := dist_ray (u := direction h) (X := x/r) (Y := y/r) rfl hr'
  rw [mul_div_cancel₀ _ hr'.ne',mul_div_cancel₀ _ hr'.ne'] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  rw [div_le_div_iff₀ hr' hR]
  linarith

end CrossZero
