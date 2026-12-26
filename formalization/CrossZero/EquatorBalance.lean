module

public import CrossZero.EquatorMonotone

@[expose] public section

/-! Uniform decomposition at fixed field for the bounded-scale chart.
The correction coefficients depend only on the field, throughout the
whole interval of reciprocal heights. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Defect Fiber
variable (f g)
open Peak (atTime adjustTime Inside)
variable {V : Two Triple → ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data} {Z : ι → Zoom}

theorem absorb (hc : 0 < c) (ht : Tendsto X F (𝓝 (origin a k 0 G A,0)))
    (hr : ∀ᶠ i in F, 0 < rad (X i).1)
    (hd : ∀ᶠ i in F, 0 < (field c (chartZ c (X i))).phaseDefect ∧
      |(X i).2| ≤ (field c (chartZ c (X i))).phaseDefect) :
    ∃ d e : ι → ℝ, Tendsto d F (𝓝 0) ∧ Tendsto e F (𝓝 0) ∧
      ∀ᶠ i in F, (X i).2 = (X i).1.2*d i + coef (X i).1*e i := by
  have hs : Tendsto (fun i => c*rad (X i).1) F (𝓝 0) := by
    have h : Tendsto (fun i => rad (X i).1) F (𝓝 0) :=
      ((rad_c (n := 1)).continuous.tendsto (origin a k 0 G A)).comp (continuousAt_fst.tendsto.comp ht)
    simpa only [mul_zero] using h.const_mul c
  have he : ∀ᶠ i in F, 0 < size (X i).1 ∧ |(X i).2| ≤ c*rad (X i).1*size (X i).1 := by
    filter_upwards [hr,hd,ht.eventually (chartZ_defect hc a k 0 G A),
      hs.eventually (gt_mem_nhds zero_lt_one)] with i hm hh hi hl
    rw [hi hm] at hh
    exact control (mul_pos hc hm) hl.le hh.1 hh.2
  let u (i : ι) := (X i).2/Center.size (X i).1
  have hu : Tendsto u F (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [he] with i hi
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hi.1]
    exact (div_le_iff₀ hi.1).mpr hi.2
  refine ⟨fun i => Peak.signedPart (X i).1.2 (u i),fun i => Peak.signedPart (coef (X i).1) (u i),
    Peak.signedPart_t hu,Peak.signedPart_t hu,?_⟩
  filter_upwards [he] with i hi
  rw [Peak.signedPart_mul,Peak.signedPart_mul,← add_mul]
  exact (mul_div_cancel₀ (X i).2 hi.1.ne').symm


theorem decompose (ha : |a| < 2) (hm : a = 0 → f.U = g.U)
    (ht : Tendsto X F (𝓝 (origin a 1 0 G A,0)))
    (hr : ∀ᶠ i in F, 0 < rad (X i).1)
    (hd : ∀ᶠ i in F, 0 < (field c (chartZ c (X i))).phaseDefect ∧
      |(X i).2| ≤ (field c (chartZ c (X i))).phaseDefect) :
    ∃ R : ι → ℝ → ℝ, ∀ᶠ y in Inside F, deriv (R y.1) y.2 < 0 ∧
      ∃ e < 0, H f g (atTime (chartZ c (X y.1)) y.2) =
        e*((X y.1).1.2 + coef (X y.1).1 * R y.1 y.2) := by
  obtain ⟨d,e,h₁,h₂,he⟩ := absorb f.station.exit.scale ht hr hd
  obtain ⟨V,hV,hv⟩ := factors f g ha hm G
  let j (i : ι) := (X i,d i,e i)
  have hj : Tendsto j F (𝓝 (anchor a G A).1) := ht.prodMk_nhds (h₁.prodMk_nhds h₂)
  have hy : Tendsto (fun y : ι × ℝ => (j y.1,y.2)) (Inside F) (𝓝 (anchor a G A)) :=
    ((hj.comp tendsto_fst).prodMk_nhds tendsto_snd).mono_left Peak.inside_le
  refine ⟨fun i t => ratio f g V (j i,t),?_⟩
  filter_upwards [hy.eventually (monotone_near f g A hV hv),
    tendsto_fst.eventually he,tendsto_fst.eventually hr,Peak.inside_time] with y hh hδ hx hs
  exact ⟨hh.2.1,_,hh.1,hh.2.2 ⟨hs,Or.inl hx⟩ hδ⟩

end CrossZero.UpperArc.Equator
