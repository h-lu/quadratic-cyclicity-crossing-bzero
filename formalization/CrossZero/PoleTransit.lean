module

public import CrossZero.PoleIngress

@[expose] public section

/-! True saddle passage from the upper turn, with a positive C⁸
coefficient multiplying the variable power of the reciprocal height. -/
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
open Real
open Peak (turnY)

namespace Ingress
variable {g} (i : g.Ingress J d)
def data (x : Family) : Node := (x.1,x.2*i.R x,i.W x)
def unit (C : Node → ℝ) (x : Family) :=
  i.W x*(i.R x)^((J:ℝ)*g.expo x.1)*C (i.data x)
lemma data0 : i.data (tip a) = (ref a,0,d) := by rw [data,i.wp];simp [tip]
lemma data_c : ContDiffAt ℝ 16 i.data (tip a) :=
  contDiffAt_fst.prodMk ((contDiffAt_snd.mul i.rc).prodMk i.wc)

lemma unit_c {C : Node → ℝ} (hC : ContDiffAt ℝ 8 C (i.data (tip a))) :
    ContDiffAt ℝ 8 (i.unit C) (tip a) := by
  have h₁ : ContDiffAt ℝ 8 (fun x : Family => (J:ℝ)*g.expo x.1) (tip a) :=
    contDiffAt_const.mul ((g.expo_c.of_le (by norm_num : (8:ℕ∞ω) ≤ 15)).comp (tip a)
      (f := @Prod.fst Settings ℝ) contDiffAt_fst)
  exact ((i.wc.of_le (by norm_num)).mul ((i.rc.of_le (by norm_num)).rpow h₁ i.rp.ne')).mul
    (hC.comp _ (f := i.data) (i.data_c.of_le (by norm_num)))

end Ingress

structure Transit (J : ℕ) (U : ℝ) where
  A : Family → ℝ
  smooth : ContDiffAt ℝ 8 A (tip a)
  pos : 0 < A (tip a)
  fly : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    Above (x.1.actual c).field (upperTurn x.1.δ (top c (turnY J x)))
      (g.lift x.1 (U^J,x.2^((J:ℝ)*g.expo x.1)*A x))

theorem transit (hc : 0 < c) (hj : 0 < J) (hn : 30 < (J:ℝ)*g.expo (ref a)) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), Nonempty (g.Transit J U) := by
  have hl := Ramified.law (p := ref a)
    (g.rate_c.of_le (by norm_num : (11:ℕ∞ω) ≤ 15)) hj hn g.region_near
  filter_upwards [hl] with U h
  obtain ⟨C,hC,hp,hf⟩ := h
  have ht : Tendsto (fun d : ℝ => (ref a,(0:ℝ),d)) (𝓝[>] 0) (𝓝 (center a)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)
  obtain ⟨d,⟨hd,hd'⟩,h₁,h₂⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (one_div_pos.mpr r.ray.pos))).and (ht.eventually
    ((hC.eventually (by simp)).and (eventually_eventually_nhds.mpr hf)))).exists
  obtain ⟨i⟩ := g.ingress hc hj hd hd'
  rw [← i.data0] at h₁ h₂
  have hw := i.wp.trans_gt hd
  refine ⟨⟨i.unit C,i.unit_c h₁,mul_pos (mul_pos hw (rpow_pos_of_pos i.rp _)) (hp _),?_⟩⟩
  filter_upwards [i.data_c.continuousAt.eventually h₂,i.rc.continuousAt.eventually (lt_mem_nhds i.rp),
    i.wc.continuousAt.eventually (lt_mem_nhds hw),i.spec] with x hx hr hw he hm hy
  have h' : Ramified.Flight g.rate g.region x.1 ((x.2*i.R x)^J,i.W x)
      (U^J,i.W x*(x.2*i.R x)^((J:ℝ)*g.expo x.1)*C (i.data x)) := hx (mul_pos hy hr) hw
  rw [mul_rpow hy.le hr.le,show i.W x*(x.2^((J:ℝ)*g.expo x.1)*i.R x^((J:ℝ)*g.expo x.1))*C (i.data x) =
    x.2^((J:ℝ)*g.expo x.1)*i.unit C x by unfold Ingress.unit;ring] at h'
  exact (he hm hy).join (g.flight hc hm h')

end Branch
end CrossZero.UpperArc.Pole
