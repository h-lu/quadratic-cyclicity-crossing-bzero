module

public import CrossZero.PoleMixed

@[expose] public section

/-! The two affine coefficients on the bounded scale face and
the limiting endpoint on the larger slow scale. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable (f : Leg w c v a) (g : Shot w c v (-a) l J)
variable {z : Zoom}
open Center

namespace Shot
variable (j : Shot w c v a l J)

lemma endpoint_face (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    j.endpoint (0,p,0) = (p.m*l)^2-p.b*(p.m*l)+p.g := by
  rw [endpoint,starY,zoom_tip hd hk ha]
  change w.reduced _ _ (0,p,j.f.star (ref a)) = _
  rw [j.f.star0,w.reduced_zero (Nat.succ_pos _)]
  rfl

lemma shift_face (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    j.shift (0,p,0) = j.f.A (tip a)*(2*p.m^2*l-p.b*p.m) := by
  let F := w.reduced c (fixedV v) ∘ j.lift
  have hm : j.mark (0,p,0) = ((0,p,0),0) := by
    simp only [mark,powZ,zoom_tip hd hk ha,tip,(Branch.weight_c j.order).2,zero_mul]
  have he (t : ℝ) : F ((0,p,0),t) = (p.m*(l+t))^2-p.b*(p.m*(l+t))+p.g := by
    simp only [F,Function.comp_apply,lift,zoom_tip hd hk ha,tip,j.f.star0,
      w.reduced_zero (Nat.succ_pos _),leading]
  have hi := ((hasDerivAt_id' (0:ℝ)).const_add l).const_mul p.m
  have hh : HasDerivAt (fun t => F ((0,p,0),t)) (2*p.m^2*l-p.b*p.m) 0 := by
    simp only [he]
    exact (((hi.pow 2).sub (hi.const_mul p.b)).add_const p.g).congr_deriv (by norm_num;ring)
  rw [shift,hm,zoom_tip hd hk ha,Fiber.divide,ite_eq_left rfl]
  exact congrArg (j.f.A (tip a) * ·) hh.deriv

lemma unit_face (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    j.unit (0,p,0) = (l^2-1)*j.f.A (tip a)/l := by
  rw [unit,zoom_tip hd hk ha]
  simp only [U,tip,j.u.expo0,zero_div,zero_mul,add_zero,j.L₀]

end Shot

def E₀ (x : Data) := g.endpoint (revZ (chartZ c x))
def V₀ (x : Data) := mixed f g (chartZ c x)

lemma E₀_c (G A : ℝ) : ContDiffAt ℝ 6 (E₀ g) (origin a 1 0 G A,0) := by
  have h := Shot.endpoint_c (p := (Center.profile a 1 G A).flip) (by simp;rfl) rfl g
  have h' := h.comp ((0:ℝ),Center.profile a 1 G A,(0:ℝ)) (f := revZ) revZ_c.contDiffAt
  rw [← chartZ_origin c] at h'
  exact (h'.of_le (by norm_num)).comp _ (chartZ_c _ _ _ _ _ _ 6)

lemma V₀_c (G A : ℝ) : ContDiffAt ℝ 6 (V₀ f g) (origin a 1 0 G A,0) := by
  have hh := mixed_c (p := Center.profile a 1 G A) f g rfl rfl rfl
  rw [← chartZ_origin c] at hh
  exact hh.comp _ (chartZ_c _ _ _ _ _ _ 6)

lemma E₀_face (G A : ℝ) : E₀ g (origin a 1 0 G A,0) = G+l*A := by
  rw [E₀,chartZ_origin]
  change g.endpoint (0,(Center.profile a 1 G A).flip,0) = _
  rw [g.endpoint_face (by simp;rfl) rfl rfl,Settings.flip_m,Settings.flip_b,Settings.flip_g]
  have he := g.e.ray.root
  unfold cubic at he
  simp only [Center.profile,Settings.m,Settings.b,Settings.g]
  linear_combination he

lemma V₀_face (G A : ℝ) :
    V₀ f g (origin a 1 0 G A,0) = g.f.A (tip (-a))*((2*l-a)*G-A) := by
  let p := Center.profile a 1 G A
  have hd : p.flip.δ = 0 := by simp [p,Center.profile,Settings.δ,Settings.flip]
  have hh := (speed_c (p := p) f g rfl rfl rfl).2
  rw [V₀,chartZ_origin,mixed,raise_base _ g.power,hh,div_one,f.edge]
  change g.unit (0,p.flip,0)*(p.g/(1-(c*0)^2*p.g))-g.shift (0,p.flip,0) = _
  rw [g.unit_face hd rfl rfl,g.shift_face hd rfl rfl,Settings.flip_m,Settings.flip_b]
  have he := g.e.ray.root
  unfold cubic at he
  have hp := g.e.ray.pos
  simp only [p,Center.profile,Settings.m,Settings.b,Settings.g,mul_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,_root_.sub_zero,div_one]
  field_simp
  linear_combination -g.f.A (tip (-a))*(G+1)*he

lemma outer (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) (hm : p.m = 0) (hp : p.g = 1) :
    comparison f g (0,p,0) = -1 := by
  rw [comparison,Shot.powZ,revZ_zoom,zoom_tip hd hk ha,tip_swap,tip,
    (Branch.weight_c g.order).2,zero_mul,add_zero]
  change -g.endpoint (0,p.flip,0) = _
  rw [g.endpoint_face (p := p.flip) (by simp [hd]) hk (by simp [ha]),Settings.flip_m,Settings.flip_g,hm,hp]
  norm_num

end CrossZero.UpperArc.Pole
