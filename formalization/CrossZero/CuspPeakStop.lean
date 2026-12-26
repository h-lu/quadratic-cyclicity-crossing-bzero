module

public import CrossZero.CuspPeakRetain

@[expose] public section

/-! At a stationary pair, the signed logarithmic gap controls
the left speed. The estimate keeps its strength at a fixed positive
tilt even when the outer family approaches the symmetric locus. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w₀ : Record} {I : Filter Record} {A : Record → Zoom} {M t y : ℝ}

variable {C : ℝ}

lemma peak_gap [NeBot F] (h : Ratios F Z ρ p 1 r)
    {f : Shot w c v p.a J} {g : Shot w c v (-p.a) J} (hm : Match f g) :
    ∃ C > (0:ℝ), ∀ᶠ i in F, C*(Z i).2.1.a ≤ Peak.W f g (Z i) := by
  obtain ⟨q,hq,he⟩ := h.W_div hm
  have hp : 0 < pos p.a+pos (-p.a) := add_pos (pos_pos _) (pos_pos _)
  obtain ⟨C,hC,hC'⟩ := exists_between hp
  have ht := hq.limit.comp (tendsto_id.prodMk h.lim.snd_nhds.snd_nhds)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,h.positive,(h.tilt.const_mul C).eventually_lt ht
    (by simpa using hC')] with i hi hu hv
  have hh : C*((Z i).2.1.a/ρ i) < q i (Z i).2.2 := hv
  rw [← mul_div_assoc,div_lt_iff₀ hu,mul_comm _ (ρ i),← hi] at hh
  exact hh.le

def BoundPeak (f : Shot w c v a J) (C : ℝ) (z : Zoom) :=
  scaleD c z * (C*z.2.1.a)*f.reduced z ≤ f.powZ z*f.unit z

lemma bound_peak (h : Both f g (zoom z)) (hr : 0 < z.1)
    (hn : numerator f g z = 0) (he : C*z.2.1.a ≤ Peak.W f g z) :
    BoundPeak f C z := by
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hr) _
  have hl := f.reduced_pos hr h.left
  have hg : 0 < g.reduced (revZ z) :=
    g.reduced_pos (z := revZ z) hr (by rw [revZ_zoom]; exact h.right)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hd.le) hl.le)
  apply le_of_mul_le_mul_right _ hg
  have hv : 0 < g.powZ (revZ z)*g.unit (revZ z) := by
    rw [Shot.powZ,Shot.unit,revZ_zoom];exact h.right.good.speed_pos
  rw [Peak.numerator] at hn
  linarith only [hn,mul_pos hv hl]

lemma peak_stop (hd : p.δ = 0) (hk : p.k = -1) (f : Shot w c v p.a J)
    (hC : 0 < C) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < z.1 → 0 < z.2.1.a → z.2.2 = 0 →
      ∀ (A : Record → Zoom) (I : Filter Record) [NeBot I], Tendsto A I (𝓝 z) →
      (∀ᶠ i in I, BoundPeak f C (A i) ∧ 0 < f.reduced (A i)) → f.endpoint z = 0 := by
  filter_upwards [power_zero_near hd hk f,(Shot.powZ_c hd hk f).eventually (by simp),
    (Shot.current_c hd hk f).eventually (by simp),(Shot.unit_c hd hk f).eventually (by simp)]
    with z hz hw hr hu hp ha he A I hI ht hb
  have hv := hr.continuousAt.tendsto.comp ht
  have hs := (((scaleD_c c (s := 1)).continuous.tendsto z).comp ht).mul
    (ht.snd_nhds.fst_nhds.fst_nhds.snd_nhds.const_mul C)
  have hh := le_of_tendsto_of_tendsto (hs.mul hv)
    ((hw.continuousAt.tendsto.comp ht).mul (hu.continuousAt.tendsto.comp ht))
    (hb.mono fun _ hi => hi.1)
  have h₀ := ge_of_tendsto hv (hb.mono fun _ hi => hi.2.le)
  obtain ⟨he₁,he₂⟩ := hz he
  rw [he₁,zero_mul] at hh
  rw [← he₂]
  exact le_antisymm (nonpos_of_mul_nonpos_right hh
    (mul_pos (pow_pos (mul_pos f.exit.scale hp) _) (mul_pos hC ha))) h₀

end CrossZero.Cusp
