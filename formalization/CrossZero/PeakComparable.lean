module

public import CrossZero.PeakCut

@[expose] public section

/-! A critical zero in the finite saddle regime is either directed
or a final simple zero or double minimum. Both auxiliary cuts are
chosen only after taking the common limit. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

namespace Limit
variable {f₀ : Shot w c v p.a J} {g₀ : Shot w c v (-p.a) J}

theorem comparable_full [NeBot F] (s : Limit F P h u p.a) (hz : Represents F P h c Z)
    (hr : Ratios F Z ρ p j r) (hj : 0 < j) (hm : Match f₀ g₀)
    (he : ScaledMixed F Z ρ f₀ g₀)
    (hp : ∀ᶠ i in F, Polar (P i).signedPhase (f₀.endpoint (Z i)) (g₀.endpoint (revZ (Z i))))
    (hc : CutRule F P h p.a)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i))
    (hx : Tendsto (fun i => (h i)^2*x i) F (𝓝 1)) :
    ∀ᶠ i in F, x i ≤ u i → (P i).D 1 (x i) = 0 →
      Classified ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  obtain ⟨ε,hε,he'⟩ := hr.span_full hm hj he
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hε one_pos)
  obtain ⟨t',ht₀,ht₁⟩ := exists_between ht
  have hte := (lt_min_iff.mp ht').1
  have ht2 := (lt_min_iff.mp ht').2
  have h₁ := s.finite_cut f₀ hz (show t ∈ Ioo 0 1 from ⟨ht,ht2⟩)
  have h₂ := s.finite_cut f₀ hz (show t' ∈ Ioo 0 1 from ⟨ht₀,ht₁.trans ht2⟩)
  have h₃ : 1-t^J < 1-t'^J := sub_lt_sub_left
    (pow_lt_pow_left₀ ht₁ ht₀.le f₀.power.ne') _
  have hspan : ∀ᶠ i in F, (P i).passes (cut f₀ Z t i) ∧
      (P i).passes (cut f₀ Z t' i) ∧
      (Prefix ((P i).D 1) (P i).signedPhase (cut f₀ Z t i) →
        ∀ Q ∈ Icc (cut f₀ Z t i) (u i), (P i).D 1 Q = 0 →
          Classified ((P i).D 1) (P i).signedPhase (u i) Q) := by
    filter_upwards [he',hu,hp,s.endpoint f₀ hz (hu.mono fun _ h => h.1),
      hz.laws f₀.exit.scale s.pos,(s.clock_limit f₀).eventually (gt_mem_nhds ht₀)]
      with i hi hh he₀ hx' ⟨hZ,hM,hP,_⟩ hT
    have hq := hi hZ hM t ⟨ht,hte⟩ (clock f₀ h P u i) ⟨hx'.1,(hT.trans ht₁).le⟩
    have hq' := hi hZ hM t' ⟨ht₀,ht₁.trans hte⟩ (clock f₀ h P u i) ⟨hx'.1,hT.le⟩
    rw [hP,hx'.2] at hq hq'
    exact ⟨(hq hh.2).1.passes,(hq' hh.2).1.passes,(hq hh.2).2 _ he₀⟩
  have hcut := hc _ _ _ _ h₁ h₂ h₃ (hspan.mono fun _ hi => hi.1)
    (hspan.mono fun _ hi => hi.2.1)
  filter_upwards [hspan,hcut,s.cut_below f₀ hz ⟨ht,ht2⟩ hx] with i hi h₀ hlt hle hzero
  exact hi.2.2 h₀ _ ⟨hlt.le,hle⟩ hzero

theorem comparable [NeBot F] (s : Limit F P h u p.a) (hz : Represents F P h c Z)
    (hr : Ratios F Z ρ p j r) (hj : 0 < j) (hm : Match f₀ g₀)
    (he : ScaledMixed F Z ρ f₀ g₀)
    (hp : ∀ᶠ i in F, Polar (P i).signedPhase (f₀.endpoint (Z i)) (g₀.endpoint (revZ (Z i))))
    (hc : CutRule F P h p.a)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i))
    (hx : Tendsto (fun i => (h i)^2*x i) F (𝓝 1)) :
    ∀ᶠ i in F, x i ≤ u i → (P i).D 1 (x i) = 0 →
      CriticalLast ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  filter_upwards [s.comparable_full hz hr hj hm he hp hc hu hx] with i hi hq hzero
  exact (hi hq hzero).1

end Limit
end CrossZero.UpperArc.Peak
