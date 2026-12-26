module

public import CrossZero.FirstHit
public import CrossZero.ProfileODE

@[expose] public section

/-! Conversion of a positively reparametrized solution, including the
two endpoints, into a segment of the original field. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval
namespace CrossZero.Saddle

theorem reclock_image {X : QuadField} {a : ℝ → ℝ} {γ : ℝ → Plane}
    (hp : ∀ t ∈ I, 0 < a t) (hc : ContinuousOn a I)
    (hd : ∀ t ∈ I, HasDerivAt γ (a t • X.eval (γ t)) t) :
    ∃ T > 0, ∃ η, Segment X η T ∧ η 0 = γ 0 ∧ η T = γ 1 ∧
      η '' Icc 0 T = γ '' I ∧
      ∀ t ∈ Icc 0 T, ∃ s ∈ I, η t = γ s ∧ (s = 1 → t = T) := by
  let b := fun s => a (clip s)
  have hb : Continuous b := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_clip
  let P := fun s => ∫ t in (0:ℝ)..s, b t
  have h0 : P 0 = 0 := by simp [P]
  have hP (t : ℝ) : HasDerivAt P (b t) t :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have hb' (t) : 0 < b t := hp _ (clip t).property
  have hM : StrictMono P := strictMono_of_deriv_pos fun t => by
    rw [(hP t).deriv]; exact hb' t
  let V := Function.invFun P
  have hV (t : ℝ) : V (P t) = t := Function.leftInverse_invFun hM.injective _
  have hv (t : ℝ) : HasDerivAt V (b t)⁻¹ (P t) := by
    have hs := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall hP) (hb.continuousAt (x := t))
    apply (hs.to_localInverse (hb' t).ne').hasDerivAt.congr_of_eventuallyEq
    filter_upwards [hs.eventually_right_inverse (hb' t).ne'] with s hs'
    exact (congrArg V hs'.symm).trans (hV _)
  have hit (t : ℝ) (ht : t ∈ Icc 0 (P 1)) : ∃ s ∈ I, P s = t := by
    exact intermediate_value_Icc zero_le_one
      (fun t _ => (hP t).continuousAt.continuousWithinAt) (show t ∈ Icc (P 0) (P 1)
        by rw [h0]; exact ht)
  refine ⟨P 1, h0.symm.trans_lt (hM zero_lt_one),γ ∘ V,?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := hit t ht
    have hvs : HasDerivAt γ (a s • X.eval (γ s)) (V (P s)) := by rw [hV]; exact hd s hs
    have hbs : b s = a s := congrArg a (coe_clip hs)
    simpa only [Function.comp_apply,hV,hbs,inv_smul_smul₀ (hp s hs).ne'] using
      hvs.scomp _ (hv s)
  · exact congrArg γ (show V 0 = 0 by simpa only [h0] using hV 0)
  · exact congrArg γ (hV 1)
  · ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨s,hs,rfl⟩ := hit t ht
      exact ⟨s,hs,(congrArg γ (hV s)).symm⟩
    rintro ⟨s,hs,rfl⟩
    exact ⟨P s,⟨h0.symm.trans_le (hM.monotone hs.1),hM.monotone hs.2⟩,congrArg γ (hV s)⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := hit t ht
    exact ⟨s,hs,congrArg γ (hV s),congrArg P⟩

theorem reclock_strict {X : QuadField} {a : ℝ → ℝ} {γ : ℝ → Plane}
    (hp : ∀ t ∈ I, 0 < a t) (hc : ContinuousOn a I)
    (hd : ∀ t ∈ I, HasDerivAt γ (a t • X.eval (γ t)) t) :
    ∃ T > 0, ∃ η, Segment X η T ∧ η 0 = γ 0 ∧ η T = γ 1 ∧
      ∀ t ∈ Icc 0 T, ∃ s ∈ I, η t = γ s ∧ (s = 1 → t = T) := by
  obtain ⟨T,hT,η,hη,h0,h1,_,h⟩ := reclock_image hp hc hd
  exact ⟨T,hT,η,hη,h0,h1,h⟩

theorem reclock {X : QuadField} {a : ℝ → ℝ} {γ : ℝ → Plane}
    (hp : ∀ t ∈ I, 0 < a t) (hc : ContinuousOn a I)
    (hd : ∀ t ∈ I, HasDerivAt γ (a t • X.eval (γ t)) t) :
    ∃ T > 0, ∃ η, Segment X η T ∧ η 0 = γ 0 ∧ η T = γ 1 ∧
      ∀ t ∈ Icc 0 T, ∃ s ∈ I, η t = γ s := by
  obtain ⟨T,hT,η,hη,h0,h1,h⟩ := reclock_strict hp hc hd
  exact ⟨T,hT,η,hη,h0,h1,fun t ht => by
    obtain ⟨s,hs,he,_⟩ := h t ht
    exact ⟨s,hs,he⟩⟩

end CrossZero.Saddle
