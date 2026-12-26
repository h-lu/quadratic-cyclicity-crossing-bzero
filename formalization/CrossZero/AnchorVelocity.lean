module

public import CrossZero.AnchorCurve

@[expose] public section

/-! At a triple point the tangent of f = D = 0 is vertical in the
three intrinsic unknowns. The statement uses the differential of
the physical shooting equations and retains all three velocities. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}

lemma column {u : Space} {y : ℝ → Space} {d e : Space} (a : Solves u (y t))
    (hy : HasDerivAt y d t) (he : HasDerivAt (arc u y) e t) :
    fderiv ℝ system (u,y t) (0,d) = (0,e) := by
  have hd := ((system_analytic (v := (u,y t)) a.1).differentiableAt (by simp)).hasFDerivAt
  have hi := hd.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk hy)
  exact hi.unique ((hasDerivAt_const t u).prodMk he)

lemma vertical_column {p : Params} (a : Triple p t)
    (hn : 0 < deriv (deriv (p.D 1)) t) :
    fderiv ℝ system (base p,vars p t) (0,0,0,1) = (0,0,0,deriv (deriv (p.D 1)) t) := by
  have hd : HasDerivAt (vars p) (0,0,1) t :=
    (hasDerivAt_const _ p.b).prodMk ((hasDerivAt_const _ p.δ).prodMk (hasDerivAt_id' _))
  have he : HasDerivAt p.f 0 t :=
    (a.1.f_smooth.differentiableAt (by simp)).hasDerivAt.congr_deriv a.critical
  have hh : HasDerivAt (p.D 1) 0 t :=
    ((a.1.D_smooth 1).here.differentiableAt (by simp)).hasDerivAt.congr_deriv a.2.2.2
  exact column (u := base p) a hd
    (he.prodMk (hh.prodMk (differentiableAt_of_deriv_ne_zero hn.ne').hasDerivAt))

lemma rank_velocity {u : Space} {y : ℝ → Space} {db dd dq ds : ℝ}
    (a : Solves u (y t)) (r : Rank u (y t))
    (hn : 0 < deriv (deriv ((unpack (u,y t)).1.D 1)) (y t).2.2)
    (hy : HasDerivAt y (db,dd,dq) t) (he : HasDerivAt (arc u y) (0,0,ds) t) :
    db = 0 ∧ dd = 0 ∧ ds = deriv (deriv ((unpack (u,y t)).1.D 1)) (y t).2.2 * dq := by
  let e := deriv (deriv ((unpack (u,y t)).1.D 1)) (y t).2.2
  have hv : fderiv ℝ system (u,y t) (0,0,0,1) = (0,0,0,e) :=
    vertical_column (p := (unpack (u,y t)).1) a hn
  have hh := column a hy he
  have hi : ((0,db,dd,dq) : Space × Space) = (ds/e) • ((0,0,0,1) : Space × Space) := by
    apply sub_eq_zero.mp
    apply r.nonsingular a hn.ne'
    rw [map_sub,map_smul,hh,hv]
    simp [div_mul_cancel₀ _ (show e ≠ 0 from hn.ne')]
  simp only [Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,mul_zero,Prod.mk.injEq,true_and] at hi
  exact ⟨hi.1,hi.2.1,by change ds = e*dq;rw [hi.2.2,mul_div_cancel₀ _ (show e ≠ 0 from hn.ne')]⟩

end CrossZero.Cusp.Anchor
