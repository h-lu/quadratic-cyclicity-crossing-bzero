module

public import CrossZero.CutSigns
public import CrossZero.OrdinaryDirection

@[expose] public section

/-! The prefix rule at any ordinary cut in a finite interior scale. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
namespace UpperArc.Center
open Horizontal
variable {N : ℕ} {M v c a k T G A : ℝ} {x : Data}
  {b : Chart (outer M) (4+1)} {w : Weight b (N+1)}

theorem ordinary_cut (hM : Fits M a k) (ho : BothOrd (profile a k G A) T)
    (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (origin a k T G A,(0:ℝ)), 0 < rad x.1 →
      let p := field c (chartZ c x)
      let Q := heightQ c (chartZ c x)
      p.openTurn Q ∧ (0 < p.phaseDefect → |p.δ| ≤ p.phaseDefect → Peak.Prefix (p.D 1) p.signedPhase Q) := by
  obtain ⟨C,hC,hv⟩ := ho.estimate hM f g
  obtain ⟨hd,hn⟩ := ordinary_coefficients hM ho f g
  obtain ⟨hu,hs⟩ := coeff_det f.entrance.reg ho
  have hp' : posCoeff (origin a k T G A) < 0 := neg_neg_of_pos (f.entrance.reg.factorN_pos a)
  have ht := chartZ_limit c a k T G A
  have hj := (zoom_c (s := 1)).continuous.continuousAt.tendsto.comp ht
  rw [zoom_zero (p := profile a k G A) rfl] at hj
  have hx : ContinuousAt (fun x : Data => x.1.1.1.1) (origin a k T G A,(0:ℝ)) := by fun_prop
  have hc : ContinuousAt (scale c) (origin a k T G A,(0:ℝ)) :=
    continuousAt_const.mul ((rad_c (n := 1)).continuous.continuousAt.comp continuousAt_fst)
  filter_upwards [ht.eventually hv,hd.cut hn hu hp' hs hC c (testD c ∘ chartZ c),hx.eventually (ok c k T),
    chartZ_defect f.exit.scale a k T G A,hj.eventually (open_near f g 0),
    hc.eventually (gt_mem_nhds (show scale c (origin a k T G A,0) < 1 by simp [scale]))]
    with x h₁ h₂ h₃ h₄ h₅ h₆ hr
  obtain ⟨hb,he⟩ := h₁ hr rfl
  have hm : 0 < (zoom (chartZ c x)).1.m := by simpa [zoom] using hr
  have hop := (h₅ hm).2.1.mpr hb
  simp only [Function.comp_apply,actual_zoom] at hop
  refine ⟨hop,fun hp hδ => ?_⟩
  rw [h₄ hr] at hp hδ
  obtain ⟨hsize,hsmall⟩ := control (mul_pos f.exit.scale hr) h₆.le hp hδ
  have hcs := h₂ hr hsize hsmall he
  have hs' : 0 < scale c x := mul_pos f.exit.scale hr
  have hd' : 0 < scaleD c (chartZ c x) := pow_pos hs' _
  obtain ⟨d,hd'',hf⟩ := hb.numerator_sign (z := chartZ c x) hr
  rw [Params.D_deriv_factor] at hf
  exact hcs.to_prefix (pow_pos hs' 3) (chartZ_signed h₃) hd'
    (Params.D_factor _ _ _) hd'' hf

end UpperArc.Center
end CrossZero

namespace CrossZero.UpperArc
open Center Horizontal
variable {a k T b g : ℝ}

namespace Finite
variable {ι : Type*} {F : Filter ι} {p : ι → Params} {h u : ι → ℝ}
    (s : Finite F p h u a k T)
include s

theorem ordinary_cut (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g)) (ho : BothOrd (bounded a k b g) T) :
    ∀ᶠ i in F, (p i).openTurn (u i) ∧
      (0 < (p i).phaseDefect → |(p i).δ| ≤ (p i).phaseDefect →
       Peak.Prefix ((p i).D 1) (p i).signedPhase (u i)) := by
  obtain ⟨M,hM,B,w,he⟩ := pair a s.regular 4 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,⟨f⟩,⟨r⟩⟩ := hc.exists
  have hpos := f.exit.scale
  rw [← bounded_profile] at ho
  have ht := (decode_limit c a k T b g).comp (s.full_chart c hb hg)
  filter_upwards [ht.eventually (Center.ordinary_cut hM ho f r),s.pos] with i hi hp
  have hz := hi (div_pos hp hpos)
  simp only [Function.comp_apply,chartZ_decode c (z := fullZoom c (h i) (p i) (u i)) rfl,fullZoom_field hpos hp,
    fullZoom_height hpos hp] at hz
  exact hz


end Finite
end CrossZero.UpperArc
