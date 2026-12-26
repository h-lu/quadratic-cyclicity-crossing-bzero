module

public import CrossZero.PoleEntry
public import CrossZero.PeakEntry

@[expose] public section

/-! Ramified entry distances. The angle is chosen after fixing the
outgoing section, so the nonzero transverse entry lies in the domain
of the local saddle law. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Fiber Equator
open Saddle hiding ref tip
variable {a c l u s t v τ β : ℝ} {p : Settings} {z : Plane} {x : Family}
variable {r : Root c a l}
namespace Branch
variable (g : Branch r) {y : Node}
variable {J : ℕ} {U d : ℝ}
open Peak (turnY turnY_c root_pow)

@[simp] lemma turn_tip (a : ℝ) (hj : 0 < J) : turnY J (tip a) = tip a := by
  simp [turnY,tip,hj.ne']
lemma turn_t (a : ℝ) (hj : 0 < J) : Tendsto (turnY J) (𝓝 (tip a)) (𝓝 (tip a)) := by
  simpa only [turn_tip a hj] using (turnY_c (n := 1) J).continuous.tendsto (tip a)

structure Ingress (J : ℕ) (d : ℝ) where
  R : Family → ℝ
  W : Family → ℝ
  rc : ContDiffAt ℝ 16 R (tip a)
  wc : ContDiffAt ℝ 16 W (tip a)
  rp : 0 < R (tip a)
  wp : W (tip a) = d
  spec : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    Above (x.1.actual c).field (upperTurn x.1.δ (top c (turnY J x)))
      (g.lift x.1 ((x.2*R x)^J,W x))

lemma ingress (hc : 0 < c) (hj : 0 < J) (hd : 0 < d) (hd' : d < 1/l) :
    Nonempty (g.Ingress J d) := by
  have hu := sub_pos.mpr hd'
  obtain ⟨i⟩ := intro_arc hc (clear_below r.ray.toRay r.ray.big.le hu.le (sub_lt_self _ hd)) hu
  let R (x : Family) := (i.R (turnY J x))^((J:ℝ)⁻¹)
  let L (x : Family) : Family := (x.1,x.2^J*i.R (turnY J x))
  have h₀ : ContDiffAt ℝ 16 (turnY J) (tip a) := (turnY_c J).contDiffAt
  have hp : 0 < i.R (turnY J (tip a)) := by rw [turn_tip _ hj];exact i.rp
  have hr : ContDiffAt ℝ 16 (fun x => i.R (turnY J x)) (tip a) := by
    have he := i.rc
    rw [← turn_tip a hj] at he
    exact he.comp _ (f := turnY J) h₀
  have hl : ContDiffAt ℝ 16 L (tip a) := contDiffAt_fst.prodMk ((contDiffAt_snd.pow J).mul hr)
  have he : L (tip a) = tip a := by simp [L,tip,hj.ne']
  refine ⟨⟨R,fun x => g.g (L x)-i.A (turnY J x),hr.rpow contDiffAt_const hp.ne',?_,
    Real.rpow_pos_of_pos hp _,?_,?_⟩⟩
  · have h₁ := g.smooth
    have h₂ := i.ac
    rw [← he] at h₁
    rw [← turn_tip a hj] at h₂
    exact (h₁.comp _ (f := L) hl).sub (h₂.comp _ (f := turnY J) h₀)
  · rw [he,g.at_tip,turn_tip _ hj,i.a0];ring
  filter_upwards [(turn_t a hj).eventually i.move,hr.continuousAt.eventually (lt_mem_nhds hp)]
    with x hx hr hm hs
  have hR : (x.2*R x)^J = x.2^J*i.R (turnY J x) := by rw [mul_pow,show R x^J = _ from root_pow hj hr]
  rw [lift,angle,hR]
  change Above _ _ (readOut c x.1 ((L x).2,g.g (L x)-(g.g (L x)-i.A (turnY J x))))
  rw [sub_sub_cancel]
  exact hx hm (pow_pos hs J)

end Branch
end CrossZero.UpperArc.Pole
