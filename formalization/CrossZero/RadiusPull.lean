module

public import CrossZero.RadiusDiagonal

@[expose] public section

/-! Pullback in the original coefficient space.  All variations of
(k,α,b,δ) below preserve the original first x² coefficient. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

variable {z : Z}

def pull (z : Z) (p : Params) := build (diag z p)

lemma pull_cont (z : Z) : Continuous (pull z) := by
  refine continuous_build.comp (g := build) (f := diag z) ?_
  apply ContDiff.continuous (𝕜 := ℝ) (n := 1)
  rw [QuadField.contDiff_iff]
  simp only [diag,Params.b,Params.α,Params.δ,Params.B,Params.k]
  repeat' apply And.intro
  all_goals fun_prop

lemma Good.ver_pos (h : Good z) : 0 < ver z := div_pos (neg_pos.mpr h.2.2) h.2.1

lemma Good.hor_sq (h : Good z) : C z*(hor z)^2 = z.t := by
  rw [hor,Real.sq_sqrt (div_pos h.1 h.2.1).le,mul_div_cancel₀ _ h.2.1.ne']

lemma change_diag (z : Z) (p : Params) (w : Plane) :
    changePoint (diag z p) w = (hor z*w.1, ver z*(w.2+z.r/z.t)-1) := by
  rw [changePoint,a_diag,n_diag]
  ext <;> simp [diag]
  ring

lemma adj_diag (z : Z) (p : Params) (w : Plane) :
    adj (diag z p) w = (ver z*w.1,hor z*w.2) := by
  rw [adj,n_diag,a_diag]
  simp [diag]

lemma pull_eval (h : Good z) (p : Params) (w : Plane) :
    (pull z p).eval w =
      (C z*(1-ver z*(w.2+z.r/z.t)-p.k*(ver z*(w.2+z.r/z.t))^2+
        (p.b+p.α*(ver z*(w.2+z.r/z.t)))*(hor z*w.1)+p.B*(hor z*w.1)^2),
       C z/ver z*(hor z*(hor z*w.1*(ver z*(w.2+z.r/z.t))+p.δ))) := by
  rw [pull,build_eval,par_diag,change_diag,s_diag,adj_diag,Params.field,Y_eval]
  simp only [q,Prod.smul_mk,smul_eq_mul,add_sub_cancel]
  ext <;> field_simp [h.ver_pos.ne']

lemma pull_p20 (h : Good z) (p : Params) : (pull z p).p20 = z.t*p.B := by
  have he (X : QuadField) :
      X.p20 = ((X.eval (1,0)).1+(X.eval (-1,0)).1-2*(X.eval (0,0)).1)/2 := by
    simp [QuadField.eval]; ring
  rw [he,pull_eval h,pull_eval h,pull_eval h]
  dsimp
  linear_combination p.B * h.hor_sq

lemma sym_pull (h : Good z) (β : ℝ) : pull z (coeff β z) = sym β z := by
  apply QuadField.ext_of_eval_eq
  intro w
  rw [pull_eval h]
  have he : C z * ver z = -L z := by
    rw [ver,mul_div_cancel₀ _ h.2.1.ne']
  have hk : C z * (coeff β z).k * (ver z)^2 = -z.v := by
    change C z * (-z.v*C z/(L z)^2) * (-L z/C z)^2 = -z.v
    field_simp [h.2.1.ne',h.2.2.ne]
  ext
  · change C z*(1-ver z*(w.2+z.r/z.t)-(coeff β z).k*(ver z*(w.2+z.r/z.t))^2+
      (0+0*(ver z*(w.2+z.r/z.t)))*(hor z*w.1)+(-β/z.t)*(hor z*w.1)^2) = _
    calc
      _ = C z - C z*ver z*(w.2+z.r/z.t) - C z*(coeff β z).k*(ver z)^2*(w.2+z.r/z.t)^2
          + (-β/z.t)*(C z*(hor z)^2)*w.1^2 := by ring
      _ = _ := by
        rw [he,hk,h.hor_sq,div_mul_cancel₀ _ h.1.ne']
        simp [C,L,sym,QuadField.eval]
        ring
  · change C z/ver z*(hor z*(hor z*w.1*(ver z*(w.2+z.r/z.t))+0)) = _
    calc
      _ = (C z*(hor z)^2)*w.1*(w.2+z.r/z.t) := by field_simp [h.ver_pos.ne']; ring
      _ = _ := by
        rw [h.hor_sq]
        simp [sym,QuadField.eval]
        field_simp [h.1.ne']; ring

end CrossZero.Radius
