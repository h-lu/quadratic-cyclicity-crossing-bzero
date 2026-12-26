module

public import CrossZero.PeakReverse

@[expose] public section

/-! At a dominant zero, all later zeros up to the same closing
turn would have the same strict crossing direction. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {β γ m : ℝ} {U : Ultrafilter ι}


lemma only_last {f : ℝ → ℝ} {x u β r : ℝ} (hx : x ≤ u)
    (hc : ContinuousOn f (Icc x u)) (hz : f x = 0)
    (h : ∀ t ∈ Icc x u, f t = 0 → 0 < r*deriv f t) :
    CriticalLast f β u x := by
  have he := h x (left_mem_Icc.mpr hx) hz
  have hr := left_ne_zero_of_mul he.ne'
  refine Or.inr ⟨Or.inl (right_ne_zero_of_mul he.ne'),?_⟩
  let g (t : ℝ) := -r*f t
  have hd (t) (ht : t ∈ Icc x u) (hh : g t = 0) : ∃ d < 0, HasDerivAt g d t := by
    have hp := h t ht ((mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hr))
    have hn := right_ne_zero_of_mul hp.ne'
    exact ⟨_,by rw [neg_mul];exact neg_neg_of_pos hp,
      (differentiableAt_of_deriv_ne_zero hn).hasDerivAt.const_mul (-r)⟩
  intro y hy hh
  exact decreasing_zeros (f := g) (continuousOn_const.mul hc) hd (left_mem_Icc.mpr hx)
    (Ioc_subset_Icc_self hy) (by simp [g,hz]) (by simp [g,hh]) hy.1

namespace Limit
variable (s : Limit F P h u a)
include s

theorem dominant_last
    (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ))
    (hk : SlowScale F P h L m γ)
    (hp : ∀ᶠ i in F, (P i).b/L i ≠ 0)
    (ha : Tendsto (fun i => (P i).α/h i/((P i).b/L i)) F (𝓝 0))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hx : Tendsto (fun i => (h i)^2*x i) F (𝓝 1))
    (ho : ∀ᶠ i in F, ∀ y ∈ Icc (x i) (u i), (P i).openTurn y) :
    ∀ᶠ i in F, x i ≤ u i → (P i).D 1 (x i) = 0 →
      CriticalLast ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  have hh : ∀ᶠ i in F, ∀ t, t ∈ Icc (x i) (u i) ∧ (P i).D 1 t = 0 →
      0 < (P i).b * deriv ((P i).D 1) t := by
    apply by_ultra_forall
    intro V hv y hy
    have ht : Tendsto (fun i => (h i)^2*y i) (V : Filter ι) (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (hx.mono_left hv) (s.height.mono_left hv)
        (hy.mono fun _ hi => mul_le_mul_of_nonneg_left hi.1.1 (sq_nonneg _))
        (hy.mono fun _ hi => mul_le_mul_of_nonneg_left hi.1.2 (sq_nonneg _))
    apply (s.lift_to hv ht).dominant_signed (hL.mono_left hv) (hl.filter_mono hv)
      (hm.mono_left hv) (hb.mono_left hv) (hg.mono_left hv) (hk.restrict hv) (hp.filter_mono hv)
      (ha.mono_left hv) (hd.filter_mono hv)
    filter_upwards [hy,ho.filter_mono hv] with i hi he
    exact ⟨(he _ hi.1).1,(he _ hi.1).passes,hi.2⟩
  filter_upwards [hh,ho] with i hi he hu hz
  exact only_last (r := (P i).b) hu (fun y hy =>
    ((he y hy).D_smooth 1).here.continuousAt.continuousWithinAt) hz
      fun y hy he' => hi y ⟨hy,he'⟩

end Limit
end CrossZero.UpperArc.Peak
