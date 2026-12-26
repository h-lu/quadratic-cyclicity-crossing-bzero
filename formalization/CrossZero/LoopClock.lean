module

public import CrossZero.PathTotals

@[expose] public section

/-! Positive time change on the whole negative half-line. The
physical time extends to minus infinity by a uniform lower bound
on the clock. The entire image, including the limit, is retained. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
open Saddle
variable {X : QuadField} {S T : Orbit} {p : Params} {z w b : Plane}
variable {v t u h a c ε Q : ℝ} {γ η : ℝ → Plane}
open MeasureTheory

def Past (X : QuadField) (z w : Plane) (S : Orbit) :=
  ∃ γ : ℝ → Plane, (∀ t ≤ 0, HasDerivAt γ (X.eval (γ t)) t) ∧ γ 0 = w ∧
    Tendsto γ atBot (𝓝 z) ∧ S = insert z (γ '' Iic 0)

theorem past_clock {a : ℝ → ℝ} (hh : 0 < h)
    (hp : ∀ t ≤ 0, h ≤ a t) (hc : ContinuousOn a (Iic 0))
    (hd : ∀ t ≤ 0, HasDerivAt γ (a t • X.eval (γ t)) t)
    (hz : Tendsto γ atBot (𝓝 z)) : Past X z (γ 0) (insert z (γ '' Iic 0)) := by
  let b := fun s => a (min s 0)
  have hb : Continuous b :=
    (hc.comp_continuous (continuous_id.min continuous_const) (fun s => mem_Iic.mpr (min_le_right s 0)))
  let P := fun s => ∫ t in (0:ℝ)..s, b t
  have h0 : P 0 = 0 := by simp [P]
  have hP (t : ℝ) : HasDerivAt P (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have hlo (t) : h ≤ b t := hp _ (min_le_right t 0)
  have hb' (t) := hh.trans_le (hlo t)
  have hM : StrictMono P := strictMono_of_deriv_pos fun t => (hP t).deriv.symm ▸ hb' t
  let V := Function.invFun P
  have hV (t : ℝ) : V (P t) = t := Function.leftInverse_invFun hM.injective _
  have hv (t : ℝ) : HasDerivAt V (b t)⁻¹ (P t) := by
    have hs := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall hP) (hb.continuousAt (x := t))
    apply (hs.to_localInverse (hb' t).ne').hasDerivAt.congr_of_eventuallyEq
    filter_upwards [hs.eventually_right_inverse (hb' t).ne'] with s hs'
    exact (congrArg V hs'.symm).trans (hV _)
  have hle (s : ℝ) (hs : s ≤ 0) : P s ≤ h*s := by
    have hg (s : ℝ) := (hP s).sub ((hasDerivAt_id' s).const_mul h)
    have hm : Monotone (fun s => P s-h*s) := monotone_of_deriv_nonneg
      (fun s => (hg s).differentiableAt) (fun s => by
        change 0 ≤ deriv (P - fun y => h*y) s
        rw [(hg s).deriv,mul_one];exact sub_nonneg.mpr (hlo s))
    simpa [h0] using hm hs
  have hit (t : ℝ) (ht : t ≤ 0) : ∃ s ≤ 0, P s = t := by
    have hl := div_nonpos_of_nonpos_of_nonneg ht hh.le
    have hpt : P (t/h) ≤ t := (hle _ hl).trans_eq (mul_div_cancel₀ _ hh.ne')
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hl
      (fun t _ => (hP t).continuousAt.continuousWithinAt)
      (show t ∈ Icc (P (t/h)) (P 0) from ⟨hpt,ht.trans_eq h0.symm⟩)
    exact ⟨s,hs.2,hs'⟩
  have ht : Tendsto V atBot atBot := by
    refine tendsto_atBot.mpr fun y => ?_
    filter_upwards [eventually_le_atBot 0,eventually_le_atBot (P y)] with t ht ht'
    obtain ⟨s,_,rfl⟩ := hit t ht
    rw [hV]
    exact hM.le_iff_le.mp ht'
  refine ⟨γ ∘ V,?_,congrArg γ (show V 0 = 0 by simpa only [h0] using hV 0),hz.comp ht,?_⟩
  · intro t ht'
    obtain ⟨s,hs,rfl⟩ := hit _ ht'
    have hvs : HasDerivAt γ (a s • X.eval (γ s)) (V (P s)) := by rw [hV];exact hd s hs
    have hbs : b s = a s := congrArg a (min_eq_left hs)
    simpa only [Function.comp_apply,hV,hbs,inv_smul_smul₀ (hh.trans_le (hp s hs)).ne'] using
      hvs.scomp _ (hv s)
  congr 1
  ext y
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨P s,(hM.monotone hs).trans_eq h0,congrArg γ (hV s)⟩
  rintro ⟨t,ht',rfl⟩
  obtain ⟨s,hs,rfl⟩ := hit _ ht'
  exact ⟨s,hs,(congrArg γ (hV s)).symm⟩

end CrossZero.Transition
