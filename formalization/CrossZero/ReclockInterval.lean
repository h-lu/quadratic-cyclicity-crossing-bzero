module

public import CrossZero.Reclock

@[expose] public section

/-! Positive clocks on an arbitrary compact interval. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace CrossZero.Saddle

theorem reclock_Icc {X : QuadField} {a : ℝ → ℝ} {γ : ℝ → Plane} {u v : ℝ}
    (hu : u < v) (hp : ∀ t ∈ Icc u v, 0 < a t) (hc : ContinuousOn a (Icc u v))
    (hd : ∀ t ∈ Icc u v, HasDerivAt γ (a t • X.eval (γ t)) t) :
    ∃ T > 0, ∃ η, Segment X η T ∧ η 0 = γ u ∧ η T = γ v ∧
      ∀ t ∈ Icc 0 T, ∃ s ∈ Icc u v, η t = γ s ∧ (s = v → t = T) := by
  let r (s : ℝ) := u + s*(v-u)
  have hn := sub_pos.mpr hu
  have hr : MapsTo r I (Icc u v) := by
    intro s hs
    dsimp [r]
    constructor <;> nlinarith [hs.1,hs.2]
  have hd' (s) (hs : s ∈ I) :
      HasDerivAt (γ ∘ r) (((v-u)*a (r s)) • X.eval ((γ ∘ r) s)) s := by
    have h : HasDerivAt r (v-u) s := by
      simpa [r] using ((hasDerivAt_id' s).mul_const (v-u)).const_add u
    rw [mul_smul]
    exact (hd _ (hr hs)).scomp _ h
  obtain ⟨T,hT,η,hη,h0,h1,hp'⟩ := reclock_strict (X := X)
    (a := fun s => (v-u)*a (r s)) (γ := γ ∘ r) (fun s hs => mul_pos hn (hp _ (hr hs)))
    (continuousOn_const.mul (hc.comp (show ContinuousOn r I by unfold r;fun_prop) hr)) hd'
  refine ⟨T,hT,η,hη,by simpa [r] using h0,by simpa [r] using h1,fun t ht => ?_⟩
  obtain ⟨s,hs,he,hu⟩ := hp' t ht
  refine ⟨r s,hr hs,he,fun h => hu ?_⟩
  apply mul_right_cancel₀ hn.ne'
  unfold r at h
  linarith

end CrossZero.Saddle
