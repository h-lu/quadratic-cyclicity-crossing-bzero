module

public import CrossZero.CornerDecompose

@[expose] public section

/-! Values and first time derivatives at the common corner.
The same limits apply on every bounded lower-coefficient face. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)

lemma flat : lastD h.d.E tip = 0 := by
  let J (t : ℝ) := h.e.j h.r.g (origin,t)*lastD h.d.E (origin,t)
  have hh := (lastD_eq (n := 17) (h.e.j_c h.r.g)).mul
    (lastD_eq (n := 14) (lastD_smooth (n := 15) h.d.smooth.contDiffAt (x := tip)))
  have hd : HasDerivAt (fun t => t^2*J t) 0 0 :=
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul hh).congr_deriv (by norm_num [tip])
  have ht : Tendsto (fun t => (origin,t)) (𝓝 0) (𝓝 tip) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : HasDerivAt (fun t => h.d.E (origin,t)) 0 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [ht.eventually h.d.law] with t hx
    change h.e.M h.r.g (origin,t)*lastD h.d.E (origin,t) = h.d.E (origin,t) at hx
    rw [← hx,End.M,h.e.ref,_root_.sub_zero]
    unfold J;ring
  exact he.deriv

lemma η_d (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    HasDerivAt (fun t => h.η (0,p,t)) 0 0 := by
  simp only [η,face hd hk ha]
  exact (lastD_eq (n := 15) h.d.smooth.contDiffAt (x := tip)).congr_deriv h.flat

lemma G_face (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) (t : ℝ) :
    h.G (0,p,t) = t*h.V (origin,t) := by
  simp [G,scaleD,lrate,face hd hk ha,h.e.ref]

lemma G_d (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    HasDerivAt (fun t => h.G (0,p,t)) 1 0 := by
  simp only [h.G_face hd hk ha]
  exact ((hasDerivAt_id' (0:ℝ)).mul (lastD_eq (n := 8) h.V_c)).congr_deriv
    (by change 1*h.V tip + 0*_ = 1;rw [h.V0];ring)

lemma ρ_face (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) (t : ℝ) :
    h.ρ (0,p,t) = p.m^2+p.b*p.m+p.g := by
  simp only [ρ,radial,atTime,face hd hk ha,show h.g.R (origin,0) = 1 from h.g.value,
    W.reduced_zero (Nat.succ_pos _),leading,Settings.flip_m,Settings.flip_b,Settings.flip_g]
  ring

lemma H₁_face (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    h.H₁ (0,p,0) = h.U tip*p.g := by
  rw [H₁,h.G_face hd hk ha,zero_mul,mul_zero,_root_.sub_zero,A,pl,
    show zoom (0,p,0) = tip from face hd hk ha,h.launch0,
    show h.L tip = 0 from h.L0 _,W.reduced_zero (Nat.succ_pos _)]
  simp [leading]

lemma input_d (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    HasDerivAt (fun t => h.m (zoom (0,p,t))) 0 0 := by
  simp only [face hd hk ha,m,End.M,h.e.ref,_root_.sub_zero]
  have hh := (hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))
  exact (hh.mul (lastD_eq (n := 17) (h.e.j_c h.r.g))).congr_deriv (by norm_num [tip])

end Pair
end CrossZero.UpperArc.Corner
