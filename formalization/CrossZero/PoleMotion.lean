module

public import CrossZero.PoleVelocity

@[expose] public section

/-! Both logarithmic velocities use the same ramified clock. -/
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

lemma power_d (hj : 0 < J) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t^J) (s^J/clock J s) s := by
  have h : 0 < (J:ℝ) := by exact_mod_cast hj
  apply ((hasDerivAt_id' s).pow J).congr_deriv
  rw [clock,mul_one,div_div_eq_mul_div,← Nat.sub_add_cancel hj]
  simp only [Nat.add_sub_cancel,pow_succ]
  field_simp

lemma height_d (hc : 0 < c) (hj : 0 < J) (hm : 0 < x.1.m) (hs : 0 < x.2) :
    ∃ d < 0, HasDerivAt (fun t => height c J (x.1,t)) d x.2 := by
  obtain ⟨d,hd,he⟩ := top_deriv hc (x := turnY J x) hm (pow_pos hs J)
  have hh := he.comp x.2 (power_d hj hs)
  exact ⟨_,mul_neg_of_neg_of_pos hd (by unfold clock;positivity),hh⟩

lemma regular_motion (hj : 0 < J) :
    ∀ᶠ x in 𝓝 (tip a), 0 < x.2 →
    Motion (clock J) (fun t => f.L (x.1,t^J)) (fun t => f.rate (x.1,t^J)) x.2 ∧
      HasDerivAt (fun t => log (f.rate (x.1,t^J))) (f.change (turnY J x)/clock J x.2) x.2 := by
  filter_upwards [(Branch.turn_t a hj).eventually f.motion] with x hx hs
  obtain ⟨⟨_,hr,he⟩,hd⟩ := hx (pow_pos hs J)
  refine ⟨⟨div_pos hs (by positivity),hr,(he.comp x.2 (power_d hj hs)).congr_deriv ?_⟩,
    (hd.comp x.2 (power_d hj hs)).congr_deriv ?_⟩ <;>
    simp only [id_eq,turnY] <;> rw [div_mul_div_cancel₀ (pow_pos hs J).ne']

def Both (x : Family) :=
  Moving w c v x.1 (fun t => height c J (x.1,t)) (clock J) (fun t => f.L (x.1,t^J))
    (fun t => g.L (x.1.flip,t)) (fun t => f.rate (x.1,t^J)) (fun t => g.speed (x.1.flip,t)) x.2

lemma near : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 → Both f g x := by
  filter_upwards [(Branch.turn_t a g.power).eventually f.gate,(swap_t a).eventually g.gate,
    regular_motion f g.power,(swap_t a).eventually g.moving] with x h₁ h₂ h₃ h₄ hm hs
  exact ⟨⟨h₁ hm (pow_pos hs J),h₂ hm hs⟩,(h₃ hs).1,(h₄ hs).1,
    height_d f.station.exit.scale g.power hm hs⟩

def physicalN (d : ℝ) (x : Family) :=
  sectionN d (cap w c v d x.1 (f.L (turnY J x))) (cap w c v d x.1.flip (g.L (swap x)))
    (f.rate (turnY J x)) (g.speed (swap x)) (f.change (turnY J x)) (g.change (swap x))

lemma gradient :
    ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 → (x.1.actual c).openTurn (height c J x) →
      ∀ d > 0, ∃ e > 0, deriv ((x.1.actual c).D d) (height c J x) = e * physicalN f g d x := by
  filter_upwards [eventually_eventually_nhds.mpr (near f g),regular_motion f g.power,
    (swap_t a).eventually g.moving] with x hx h₁ h₂ hm hs ho d hd
  have hy : ∀ᶠ y in 𝓝 x, Both f g y := by
    filter_upwards [hx,continuousAt_fst.fst.fst.eventually (lt_mem_nhds hm),
      continuousAt_snd.eventually (lt_mem_nhds hs)] with y hy hm' hs'
    exact hy hm' hs'
  have hi := (show ContinuousAt (fun t => (x.1,t)) x.2 by fun_prop).eventually hy
  exact Moving.gradient (q := fun t => height c J (x.1,t)) (m := clock J) (p := x.1)
    (y := fun t => f.L (x.1,t^J)) (z := fun t => g.L (x.1.flip,t))
    (u := fun t => f.rate (x.1,t^J)) (j := fun t => g.speed (x.1.flip,t))
    (α := f.change (turnY J x)) (β := g.change (swap x)) hi ho hd (h₁ hs).2 (h₂ hs).2

end CrossZero.UpperArc.Pole
