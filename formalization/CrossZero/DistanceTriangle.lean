module

public import CrossZero.DistanceAffine

@[expose] public section

/-! Equation (trifield) and the exact three sides in the original
(x,y) coordinates. The coordinate multiplier does not depend on the
perturbation parameter. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius Power.Upper.Triangle

def axes (d : ℝ) : Radius.Z := (0,-1,d,1,1)
def Zfield (d : ℝ) := sym d (axes d)
def height (d : ℝ) := (1+2*d)/d
def stretch (d : ℝ) : Aff := affine (diag (axes d) 0)
def A (d : ℝ) := Real.sqrt (d*(1+d))
def edge (d : ℝ) (z : Plane) := A d * |z.1| + d*z.2
def sides (d : ℝ) : Orbit := {z | 0 ≤ q z ∧ edge d z ≤ 1 ∧ (q z = 0 ∨ edge d z = 1)}
def triangle (d : ℝ) := poincareEmbed '' sides d

variable {d : ℝ}

lemma Zfield_eval (d : ℝ) (z : Plane) :
    (Zfield d).eval z = (-z.2-d*z.1^2+d*z.2^2,z.1*(1+z.2)) := by
  simp [Zfield,sym,axes,QuadField.eval]
  constructor <;> ring

lemma axes_C (d : ℝ) : C (axes d) = 1+d := by simp [C,axes,Z.p,Z.l,Z.r,Z.t,Z.v]
lemma axes_L (d : ℝ) : L (axes d) = -(1+2*d) := by simp [L,axes,Z.l,Z.v,Z.r,Z.t]; ring

lemma axes_good (hd : 0 < d) : Good (axes d) := by
  rw [Good,axes_C,axes_L]
  exact ⟨one_pos,by positivity,by linarith⟩

lemma height_large (hd : 0 < d) : 2 < height d := by
  rw [height,lt_div_iff₀ hd]
  linarith

lemma height_sub (hd : 0 < d) : height d - 2 = 1/d := by
  unfold height
  field_simp
  ring

lemma centre_eq (hd : 0 < d) : centre (height d) = coeff d (axes d) := by
  unfold centre Power.ref model exponent coeff
  rw [height_sub hd,axes_C,axes_L,Melnikov.c,height]
  simp only [axes,Prod.mk.injEq,and_true]
  constructor <;> field_simp
  ring

lemma diag_nondeg (hd : 0 < d) (p : Params) :
    0 < determinant (diag (axes d) p) ∧ 0 < s (diag (axes d) p) := by
  have h := axes_good hd
  have hh : 0 < hor (axes d) := Real.sqrt_pos.mpr (div_pos h.1 h.2.1)
  have hv := h.ver_pos
  rw [determinant,a_diag,n_diag,s_diag]
  exact ⟨by simp [diag,mul_pos hh hv],div_pos h.2.1 hv⟩

lemma stretch_apply (hd : 0 < d) (z : Plane) :
    stretch d z = (hor (axes d)*z.1,ver (axes d)*q z-1) := by
  rw [stretch,affine_apply (diag_nondeg hd 0).1.ne',change_diag]
  simp [axes,Z.r,Z.t,q,add_comm]

lemma push_pull (hd : 0 < d) (p : Params) :
    ∃ c > 0, (pull (axes d) p).pushforward (stretch d) c = p.field := by
  obtain ⟨hh,hs⟩ := diag_nondeg hd p
  have he : stretch d = affine (diag (axes d) p) := by
    ext z
    all_goals rw [stretch,affine_apply (diag_nondeg hd 0).1.ne',affine_apply hh.ne',
      change_diag,change_diag]
  refine ⟨rate (diag (axes d) p),inv_pos.mpr (mul_pos hs hh),?_⟩
  rw [he,pull,push_build hh.ne' hs.ne',par_diag]

lemma height_limit : Tendsto height (𝓝[>] 0) atTop := by
  have hh : Tendsto (fun d : ℝ => 1/d) (𝓝[>] 0) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [self_mem_nhdsWithin, hh.eventually (eventually_ge_atTop b)] with d hd he
  linarith [height_sub hd]

end CrossZero.Distance
