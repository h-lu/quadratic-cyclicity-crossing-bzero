module

public import CrossZero.PathHeights

@[expose] public section

/-! The upper endpoint is an actual nonregular turn. No regular
turn can lie above it, by the sign rule for the same quadratic field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
namespace Setup
variable {P : Setup} {A η e : ℝ}
variable {i j m : ℝ}
variable {M : ℝ}

lemma uniform_coord {W : Family → Prop} (hw : ∀ᶠ x in 𝓝 (Peak.ref 1,(0:ℝ)), W x) :
    Uniform (fun r g δ => W (coord (atPath r 0 g δ))) := by
  apply uniform
  intro U G V g v hU hg hv _
  have hr := tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)
  have hd : Tendsto (fun r => r^2*V r) (U : Filter ℝ) (𝓝 0) := by
    simpa using (hr.pow 2).mul hv
  have ht : Tendsto (fun r => atPath r 0 (G r) (r^2*V r))
      (U : Filter ℝ) (𝓝 (atPath 0 0 g 0)) :=
    ((hr.prodMk_nhds tendsto_const_nhds).prodMk_nhds hg).prodMk_nhds hd
  have hc := (coord_c (s := 1)).continuous.tendsto (atPath 0 0 g 0)
  rw [coord_face] at hc
  exact (hc.comp ht).eventually hw

lemma cap_near (P : Setup) (M : ℝ) (hs : 0 < s) (hs' : s < 1) :
    Uniform (fun r g δ =>
      ContDiffAt ℝ 16 P.l.e.E (coord (atPath r 0 g δ)).1 ∧
      ¬ (P.family r δ g).regular (P.height r δ g 0) ∧
      M < P.height r δ g s ∧ (P.c*r)^2*P.height r δ g s ≤ 1-s^P.J/2) := by
  have hj := P.power
  have hE : ContinuousAt (fun x : Family => P.l.e.E x.1 - x.2) (Peak.ref 1,0) :=
    P.l.e.height_c.continuousAt
  have ht : ContinuousAt (fun x : Family => M*(P.c*x.1.m)^2) (Peak.ref 1,0) := by
    unfold Settings.m;fun_prop
  have hz : M*(P.c*(Peak.ref 1).m)^2 < P.l.e.E (Peak.ref 1) - (0:ℝ)-s^P.J := by
    rw [P.l.e.atRef];simpa [Peak.ref] using pow_lt_one₀ hs.le hs' hj.ne'
  have he : P.l.e.E (Peak.ref 1)-(0:ℝ) < 1+s^P.J/2 := by
    rw [P.l.e.atRef];linarith [pow_pos hs P.J]
  have hc := uniform_coord (continuousAt_fst.eventually (P.l.e.smooth.eventually (by simp)))
  have hr := uniform_coord (P.l.e.regular P.pos)
  have hb := uniform_coord (ht.eventually_lt (hE.sub continuousAt_const) hz)
  have hu := uniform_coord (hE.eventually (gt_mem_nhds he))
  unfold Uniform
  filter_upwards [hc,hr,hb,hu,self_mem_nhdsWithin] with r h₁ h₂ h₃ h₄ h₀ g δ hg hd
  have hm : 0 < (coord (atPath r 0 g δ)).1.m := by rw [coord_m];exact h₀
  have hh := h₂ g δ hg hd hm
  rw [actual_eq,Peak.Cap.height,coord_t,coord_m] at hh
  have h₅ := h₃ g δ hg hd
  change M*(P.c*(coord (atPath r 0 g δ)).1.m)^2 < P.endpoint r δ g - (0:ℝ)-s^P.J at h₅
  rw [coord_m,_root_.sub_zero] at h₅
  have hp := sq_pos_of_pos (mul_pos P.pos (show 0 < r from h₀))
  have h₆ : P.endpoint r δ g - 0 < 1+s^P.J/2 := h₄ g δ hg hd
  refine ⟨h₁ g δ hg hd,?_,?_,?_⟩
  · rw [height_zero]
    change ((P.family r δ g).regular ((P.endpoint r δ g-0)/(P.c*r)^2) ↔ (0:ℝ) < 0) at hh
    rw [_root_.sub_zero] at hh
    exact mt hh.mp (lt_irrefl _)
  · rw [height_eq];exact (lt_div_iff₀ hp).mpr h₅
  rw [height_eq,mul_div_cancel₀ _ hp.ne']
  linarith

end Setup
end CrossZero.Transition
