module

public import CrossZero.LoopLanding

@[expose] public section

/-! Both limiting feet lie strictly inside the ordinary passage
region on the entire path. The setup is chosen with both required
regular exit sections, at the same scale as the fold construction. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc Saddle
variable {a c h r v t y u g δ s ε ξ Q : ℝ}

lemma left_ordinary (hg : |g| ≤ 1/16) : Ordinary (leftP g) uL := by
  refine (ordinary_iff _ _).mpr ⟨L_pos,fun t ht => ?_⟩
  change 0 < t^2- -μ*t+g
  unfold μ
  nlinarith [(abs_le.mp hg).1,L_bounds.1]

lemma right_ordinary (hg : |g| ≤ 1/16) : Ordinary (rightP g) uR := by
  refine (ordinary_iff _ _).mpr ⟨R_pos,fun t ht => ?_⟩
  change 0 < t^2- - -μ*t+g
  unfold μ
  have hx : 3/2 < t := by linarith [root_diff,L_bounds.1]
  nlinarith [(abs_le.mp hg).1]

lemma outlets : ∃ P : Setup, P.l.Outlet ∧ P.j.Outlet := by
  obtain ⟨M,hM,b,w,he⟩ := Peak.pair 1 3
  have hl := Section.at_line_end b hM.1 hM.2.1 (Peak.pos_pos (-1))
  have hr := Section.at_line_end b hM.1 hM.2.2 (Peak.pos_pos (- -1))
  obtain ⟨c,hc,hl',hr'⟩ := (he.and (hl.and hr)).exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,l,j,_⟩ := hJ.exists
  exact ⟨⟨M,hM,b,w,c,J,v,l,j⟩,hl',hr'⟩

namespace Setup
variable {P : Setup} {A η e i j m M ρ : ℝ}

def setting (r g δ : ℝ) := (data g δ).stretch r

lemma setting_flip (r g δ : ℝ) : (data g δ).flip.stretch r = (setting r g δ).flip := by
  simp [setting,Settings.flip,Settings.stretch,Settings.b]

lemma setting_m (r g δ : ℝ) : (setting r g δ).m = r := by simp [setting,data,Settings.m,Settings.stretch]
lemma setting_actual (P : Setup) (r g δ : ℝ) :
    (setting r g δ).actual P.c = P.family r δ g := actual_eq P.c (atPath r 0 g δ)

def FollowsBoth (P : Setup) (r g δ : ℝ) :=
  Peak.Frame.Follows P.l.e P.J (setting r g δ) ∧
  Peak.Frame.Follows P.j.e P.J (setting r g δ).flip

lemma follows_both (hl : P.l.Outlet) (hj : P.j.Outlet) : Uniform P.FollowsBoth := by
  apply uniform
  intro U G V g v hU hg hv hg'
  let Z := fun r => data (G r) (r^2*V r)
  have ht : Tendsto id (U : Filter ℝ) (𝓝[>] 0) := hU
  have h₀ : Tendsto (fun r => r^2*V r) (U : Filter ℝ) (𝓝 0) := by
    simpa using ((ht.mono_right nhdsWithin_le_nhds).pow 2).mul hv
  have hz : Tendsto Z (U : Filter ℝ) (𝓝 (leftP g)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hg.prodMk_nhds h₀))
  have hzr : Tendsto (Settings.flip ∘ Z) (U : Filter ℝ) (𝓝 (rightP g)) :=
    ((Settings.flip_c (n := 1)).continuous.tendsto (leftP g)).comp hz
  have hk (r : ℝ) : (Z r |>.actual (P.c*r)).k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by change (-1:ℝ) ≤ 0;norm_num)
  have h₁ := P.l.follows (p := leftP g) hl P.fits.1 P.fits.2.1 rfl rfl (left_ordinary hg') ht hz
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall hk)
  have h₂ := P.j.follows (p := rightP g) hj P.fits.1 P.fits.2.2 neg_zero rfl (by
    change Ordinary (rightP g) (Peak.pos (- -1))
    rw [neg_neg];exact right_ordinary hg') ht hzr
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall hk)
  filter_upwards [h₁,h₂] with r h₁' h₂'
  refine ⟨h₁',?_⟩
  rw [← setting_flip]
  exact h₂'

end Setup
end CrossZero.Transition
