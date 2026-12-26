module

public import CrossZero.PeakDefect

@[expose] public section

/-! Relative flatness at a true zero, without a lower bound on the
distance to the upper endpoint, or on either slow speed. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+2)} {x : Family}

open Center

def conePos := {y : Triple | y ∈ cone ∧ 0 < y.2}

lemma relative (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 → (x.1.actual c).passes (f.top x) →
      (x.1.actual c).f (f.top x) = 0 →
      |x.1.δ| ≤ (c*x.1.m)^N * (x.1.actual c).phaseDefect := by
  obtain ⟨R,hR,he⟩ := power f g
  have hg : ∀ᶠ x in 𝓝 (basePt (-1) 0,a), x.1 ∈ conePos → R (axis c x) = 0 := by
    filter_upwards [vanish_axis f g] with x hx hm
    have hh := hx hm
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (show 0 < (axis c x).1.m from hm.1).ne')
  have hs : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), baseOf x ∈ conePos → swap x = x → R x = 0 := by
    filter_upwards [vanish_symmetric f g] with x hx hm h
    have hh := hx hm.1 hm.2 h
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (show 0 < x.1.m from hm.1).ne')
  obtain ⟨U,V,W,hU,hV,hW,hf⟩ := factors_on (hR.of_le (by norm_num)) hg hs
  obtain ⟨hc,hp⟩ := shift_c f g
  let L (x : Family) := shift b c x+x.1.m^(N+2)*W x
  have hl : ContinuousAt L (ref a,0) :=
    hc.continuousAt.add ((continuousAt_fst.fst.fst.pow _).mul hW)
  have hl' : 0 < L (ref a,0) := by simpa only [L,ref,m_limit,zero_pow (by omega : N+2 ≠ 0),
    zero_mul,add_zero] using hp
  filter_upwards [drift_near f.exit.scale N hl hU hV hl',hf,split f g,both_near f g]
    with x hd h₁ h₂ h₃ hm ht ho hz
  apply hd hm
  rw [h₂ ((h₃ hm ht).1.mp ho),he,h₁ ⟨hm,ht⟩] at hz
  unfold L
  linear_combination hz

namespace Shot
variable {w : Weight b (N+1)} (f : Shot w c v a J)

def coord (x : Family) : Family := (x.1,(f.e.E x.1-x.2)^((J:ℝ)⁻¹))

lemma displacement_t : Tendsto (fun x : Family => f.e.E x.1-x.2) (𝓝 (ref a,1)) (𝓝 0) := by
  have h : ContinuousAt (fun x : Family => f.e.E x.1-x.2) (ref a,1) :=
    (f.e.smooth.continuousAt.comp (f := Prod.fst) continuousAt_fst).sub continuousAt_snd
  simpa only [f.e.atRef,sub_self] using h.tendsto

lemma coord_t : Tendsto f.coord (𝓝 (ref a,1)) (𝓝 (ref a,0)) := by
  have hj : 0 < (J:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast f.power)
  have hr := (Real.continuous_rpow_const hj.le).tendsto 0
  rw [Real.zero_rpow hj.ne'] at hr
  exact continuousAt_fst.tendsto.prodMk_nhds (hr.comp f.displacement_t)

lemma coord_near : ∀ᶠ x in 𝓝 (ref a,(1:ℝ)), 0 < x.1.m →
    (x.1.actual c).regular (Q c x) →
      0 < (f.coord x).2 ∧ f.physical (f.coord x) = x := by
  have h := continuousAt_fst.tendsto.prodMk_nhds f.displacement_t
  filter_upwards [h.eventually (f.e.regular f.exit.scale)] with x hx hm hr
  have he : f.e.height (x.1,f.e.E x.1-x.2) = x.2 := sub_sub_cancel _ _
  have hh : (x.1.actual c).regular (f.e.height (x.1,f.e.E x.1-x.2)/(c*x.1.m)^2) := by
    rw [he];exact hr
  have hp : 0 < f.e.E x.1-x.2 := (hx hm).mp hh
  exact ⟨Real.rpow_pos_of_pos hp _,Prod.ext rfl (by
    simp only [physical,coord,turnY,root_pow f.power hp,he])⟩

end Shot

theorem drift_scaled (a : ℝ) (N : ℕ) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 (ref a,(1:ℝ)), 0 < x.1.m →
      (x.1.actual c).root (Q c x) →
      |x.1.δ| ≤ (c*x.1.m)^N*(x.1.actual c).phaseDefect := by
  obtain ⟨M,_,b,w,he⟩ := pair a (N+1)
  filter_upwards [he] with c hc
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,g,_⟩ := hJ.exists
  filter_upwards [f.coord_near,f.coord_t.eventually (relative f g)] with x hx hh hm hr
  obtain ⟨ht,hp⟩ := hx hm hr.1
  have he : f.top (f.coord x) = Q c x := by rw [Shot.top,hp]
  rw [he] at hh
  exact hh hm ht hr.2.1 hr.2.2

end CrossZero.UpperArc.Peak
