module

public import CrossZero.OrdinaryCoefficients

@[expose] public section

/-! The divided coefficients of the finite comparison and the
smooth numerator at a bounded ordinary turn, including both centres. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Center
open Horizontal
variable {N : ℕ} {M v c a k T G A : ℝ}
  {b : Chart (outer M) (4+1)} {w : Weight b (N+1)}

def actionD (f : Side w c v a k T) (g : Side w c v (-a) k T) := comparison f g ∘ chartZ c
def actionN (f : Side w c v a k T) (g : Side w c v (-a) k T) := numerator f g ∘ chartZ c

lemma ordinary_forms (hM : Fits M a k) (ho : BothOrd (profile a k G A) T)
    (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    FormAt (actionD f g) massCoeff meanCoeff (origin a k T G A) ∧
    FormAt (actionN f g) posCoeff slopeCoeff (origin a k T G A) := by
  let y := origin a k T G A
  let p := profile a k G A
  have hr := f.entrance.reg
  have hf : ContDiffAt ℝ 4 (comparison f g) (0,p,T) :=
    (ho.comparison_c f g).of_le (by norm_num)
  have hg : ContDiffAt ℝ 4 (numerator f g) (0,p,T) := numerator_c (p := p) rfl f g
  rw [← chartZ_origin] at hf hg
  have hv : ∀ᶠ x in 𝓝 y, 0 < rad x → x.2 = 0 → coef x = 0 →
      slice (actionD f g) x = 0 ∧ slice (actionN f g) x = 0 := by
    have hs : ContinuousAt (fun x : Axes => (x,(0:ℝ))) y := by fun_prop
    have ht := (chartZ_limit c a k T G A).comp hs.tendsto
    filter_upwards [ht.eventually (ho.vanish hM f g),
      hs.eventually (chartZ_defect f.exit.scale a k T G A)] with x hx hd hp ha hc
    apply hx hp rfl rfl
    change (field c (chartZ c (x,0))).phaseDefect = 0
    rw [hd hp,ha,hc,abs_zero,mul_zero,mul_zero,add_zero]
  have hl : ∀ᶠ x in 𝓝 y,
      slice (actionD f g) (face x) = x.2*massCoeff x + coef x*meanCoeff x ∧
      slice (actionN f g) (face x) = x.2*posCoeff x + coef x*slopeCoeff x := by
    have ht : Tendsto front (𝓝 y) (𝓝 (p,T)) := (front_c (n := 1)).continuous.tendsto _
    filter_upwards [ht.eventually (zero_face (p := p) f g),ht.eventually (ho.near hr)]
      with x hx hy
    obtain ⟨hu,ht'⟩ := hy rfl rfl
    obtain ⟨hd,hn⟩ := hx rfl
    simp only [slice,actionD,actionN,Function.comp_apply,chartZ_face]
    exact ⟨hd.trans (leading_D ht' hu),hn.trans (leading_N ht')⟩
  exact ⟨⟨hf.comp _ (f := chartZ c) (chartZ_c _ _ _ _ _ _ 4),
    hv.mono fun _ h r u v => (h r u v).1,hl.mono fun _ h => h.1⟩,
    ⟨hg.comp _ (f := chartZ c) (chartZ_c _ _ _ _ _ _ 4),
    hv.mono fun _ h r u v => (h r u v).2,hl.mono fun _ h => h.2⟩⟩

theorem ordinary_coefficients (hM : Fits M a k) (ho : BothOrd (profile a k G A) T)
    (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    let y := origin a k T G A
    Coeffs (actionD f g) y (massCoeff y) (meanCoeff y) ∧
    Coeffs (actionN f g) y (posCoeff y) (slopeCoeff y) := by
  obtain ⟨hd,hn⟩ := ordinary_forms hM ho f g
  obtain ⟨hd₀,hn₀⟩ := ordinary_forms hM (profile_axis f.entrance.reg a) f g
  obtain ⟨hu,hv,hj,hl⟩ := coefficients_c f.entrance.reg ho
  exact ⟨hd.expand hd₀ hu hv,hn.expand hn₀ hj hl⟩

end CrossZero.UpperArc.Center
