module

public import CrossZero.LoopBoth

@[expose] public section

/-! Identification of both limiting endpoints with the unique
upper saddle of the same physical field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc Saddle
variable {a c h r v t y u g δ s ε ξ Q : ℝ}

namespace Setup
variable {P : Setup} {A η e i j m M ρ : ℝ}

structure Prepared (P : Setup) (r g δ : ℝ) : Prop where
  both : P.FollowsBoth r g δ
  reflected : P.j.e.E (setting r g δ).flip = P.endpoint r δ g
  saddle : UpperSaddle (P.family r δ g).field (upperTurn (P.family r δ g).δ (P.height r δ g 0))

lemma prepared (hl : P.l.Outlet) (hj : P.j.Outlet) : Uniform P.Prepared := by
  have hh : ∀ᶠ x : Family in 𝓝 (Peak.ref 1,0), 4*(P.c*x.1.m)^2 < P.l.e.E x.1 := by
    have hc : ContinuousAt (fun x : Family => 4*(P.c*x.1.m)^2) (Peak.ref 1,0) := by
      unfold Settings.m;fun_prop
    exact hc.eventually_lt (P.l.e.smooth.continuousAt.comp
      (f := @Prod.fst Settings ℝ) continuousAt_fst)
      (by rw [P.l.e.atRef];simp [Peak.ref])
  have h := uniform_coord (hh.and (continuousAt_fst.eventually
    (P.l.e.equilibrium.and (P.l.e.reflect P.j.e))))
  unfold Uniform
  filter_upwards [h,follows_both hl hj,params_near P.c saddle_near,self_mem_nhdsWithin]
    with r h₁ h₂ h₃ hr g δ hg hd
  obtain ⟨hp,he,hrf⟩ := h₁ g δ hg hd
  have hm : 0 < (setting r g δ).m := by rw [setting_m];exact hr
  have h₀ := sq_pos_of_pos (mul_pos P.pos hm)
  change 4*(P.c*(setting r g δ).m)^2 < P.l.e.E (setting r g δ) at hp
  have hy : 0 < P.l.e.E (setting r g δ) := (mul_pos (by norm_num : (0:ℝ) < 4) h₀).trans hp
  change Peak.rest P.c (setting r g δ) (P.l.e.E (setting r g δ)) = 0 at he
  rw [Peak.rest_actual P.pos hm hy,P.setting_actual] at he
  have hz := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (div_pos h₀ hy).ne')
  refine ⟨h₂ g δ hg hd,hrf,h₃ g δ hg hd _ ?_ ?_⟩
  · rw [height_zero]
    have ht := (lt_div_iff₀ h₀).mpr hp
    rw [setting_m] at ht
    exact ht
  rw [setting_m] at hz
  rw [height_zero]
  exact hz

lemma height_right (hp : P.Prepared r g δ) (t : ℝ) :
    Peak.Frame.heightAt P.j.e P.J ((setting r g δ).flip,t) = P.height r δ g t := by
  simp only [Peak.Frame.heightAt,hp.reflected,Settings.flip_m,setting_m,P.height_eq]

lemma setting_c (r δ : ℝ) : Continuous (fun g => setting r g δ) := by
  unfold setting data Settings.stretch Settings.m Settings.a Settings.b Settings.δ Settings.g Settings.k
  fun_prop

end Setup
end CrossZero.Transition
