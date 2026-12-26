module

public import CrossZero.PathBand

@[expose] public section

/-! Uniformity in all allowed parameters. The same small radius
works at every turn in a fixed interior band. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}

def Uniform (W : ℝ → ℝ → ℝ → Prop) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ g δ, |g| ≤ 1/16 → δ ∈ Icc 0 (r^2) → W r g δ

lemma uniform {W : ℝ → ℝ → ℝ → Prop} (h : ∀ (U : Ultrafilter ℝ) (G V : ℝ → ℝ) (g v : ℝ),
    (U : Filter ℝ) ≤ 𝓝[>] 0 → Tendsto G (U : Filter ℝ) (𝓝 g) →
    Tendsto V (U : Filter ℝ) (𝓝 v) → |g| ≤ 1/16 →
    ∀ᶠ r in (U : Filter ℝ), W r (G r) (r^2*V r)) : Uniform W := by
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z : ℝ × ℝ, |z.1| ≤ 1/16 ∧ z.2 ∈ Icc 0 1 →
      W r z.1 (r^2*z.2) := by
    apply Peak.by_ultra_forall
    intro U hU z hz
    obtain ⟨g,hg,ht⟩ := ultra_limit (f := fun r => (z r).1) isCompact_Icc
      (hz.mono fun _ hi => abs_le.mp hi.1)
    obtain ⟨v,hv,hv'⟩ := ultra_limit (f := fun r => (z r).2) isCompact_Icc
      (hz.mono fun _ hi => hi.2)
    exact h U _ _ _ _ hU ht hv' (abs_le.mpr hg)
  unfold Uniform
  filter_upwards [hh,self_mem_nhdsWithin] with r hr h₀ g δ hg hd
  have hp := sq_pos_of_pos (show 0 < r from h₀)
  have he := hr (g,δ/r^2) ⟨hg,div_nonneg hd.1 hp.le,(div_le_one hp).mpr hd.2⟩
  simpa only [mul_div_cancel₀ _ hp.ne'] using he

lemma params_near (c : ℝ) {W : Params → Prop} (hw : ∀ᶠ p in 𝓝 (0:Params), W p) :
    Uniform (fun r g δ => W (params (c*r) g δ)) := by
  apply uniform
  intro U G V g v hU hg hv _
  exact (path_t c (tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)) hg hv).eventually hw

lemma uniform_finite (hc : 0 < c) (M : ℝ) :
    Uniform (fun r g δ => ∀ y ∈ Icc (64:ℝ) M, (params (c*r) g δ).openTurn y ∧
      0 < (params (c*r) g δ).f y) := by
  apply uniform
  intro U G V g v hU hg hv _
  apply Peak.by_ultra_forall
  intro U' h' H hh
  obtain ⟨y,hy,ht⟩ := ultra_limit isCompact_Icc hh
  exact bounded_turn hc (tendsto_id.mono_left (h'.trans hU))
    (hg.mono_left h') (hv.mono_left h') ht hy.1

lemma uniform_band (hc : 0 < c) (he : 0 < ε) :
    Uniform (fun r g δ => ∀ y, 64 ≤ y ∧ Band 1 ε (params (c*r) g δ) y →
      (params (c*r) g δ).openTurn y) := by
  apply uniform
  intro U G V g v hU hg hv hg'
  apply Peak.by_ultra_forall
  intro U' h' H hh
  have hr := tendsto_id.mono_left (h'.trans hU)
  rcases unbounded_or_cap H U' with ht|⟨M,hm⟩
  · exact passage_high hc he hr (hg.mono_left h') (hv.mono_left h') ht
      (abs_le.mp hg').1 (hh.mono fun _ hi => hi.2)
  obtain ⟨y,hy,ht⟩ := ultra_limit (f := H) (isCompact_Icc (a := 64) (b := M))
    ((hh.and hm).mono fun _ hi => ⟨hi.1.1,hi.2⟩)
  exact (bounded_turn hc hr (hg.mono_left h') (hv.mono_left h') ht hy.1).mono fun _ hi => hi.1

end CrossZero.Transition
