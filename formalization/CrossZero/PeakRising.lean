module

public import CrossZero.PeakLogSign

@[expose] public section

/-! In the dominant direction every zero at the finite saddle
is simple and ascending in the unreversed upper-height coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


def gapRatio (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (u : ℝ) :=
  scaleD c z*(gapZ f g z/u)
def logRatioU (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (u : ℝ) :=
  scaleD c z*((g.logUnit (swap (zoom z))-f.logUnit (zoom z))/u)

lemma Both.balance (hh : Both f g (zoom z)) (u : ℝ)
    (hz : (field c z).D 1 (f.top (zoom z)) = 0) :
    originCost f g z u + gapRatio f g z u*(-(J:ℝ)*Real.log z.2.2) - logRatioU f g z u = 0 := by
  have he := hh.comparison (scaleD c z)
  rw [actual_zoom,Params.D_factor,hz,mul_zero] at he
  rw [origin_formula,gapRatio,logRatioU,Shot.logUnit,Shot.logUnit,gapZ]
  change _ + _ * Peak.Z J (zoom z).2 - _ = _
  linear_combination -he/u

lemma Both.positive (hh : Both f g (zoom z)) (hr : 0 < z.1) {u : ℝ} (hu : 0 < u)
    (hn : 0 < transient f g z/u/z.2.2*z.2.2 + gapRatio f g z u*(g.reduced (revZ z)*f.reduced z)) :
    0 < deriv ((field c z).D 1) (f.top (zoom z)) := by
  have ht : 0 < z.2.2 := hh.left.good.time
  rw [div_mul_cancel₀ _ ht.ne',gapRatio] at hn
  have h : 0 < numerator f g z/u := by
    rw [transient_identity]
    convert hn using 1
    ring
  obtain ⟨d,hd,he⟩ := hh.numerator_sign hr
  rw [Params.D_deriv_factor] at he
  exact pos_of_mul_pos_right (he.trans_gt (mul_pos hd ((div_pos_iff_of_pos_right hu).mp h)))
    (sq_nonneg _)

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

theorem rising (hm : Match i₀ i₁) (hc : StrongCost F Z ρ i₀ i₁)
    (hv : ∀ᶠ i in F, 0 < (Z i).1 ∧ Both i₀ i₁ (zoom (Z i)))
    (hz : ∀ᶠ i in F, (field c (Z i)).D 1 (i₀.top (zoom (Z i))) = 0) :
    ∀ᶠ i in F, 0 < deriv ((field c (Z i)).D 1) (i₀.top (zoom (Z i))) := by
  obtain ⟨d,hd,B,hB,C,h⟩ := hc
  have hJ : 0 < (J:ℝ) := by exact_mod_cast i₀.power
  have ht : ∀ᶠ i in F, 0 < (Z i).2.2 := hv.mono fun _ h => h.2.left.good.time
  have h₁ : Tendsto (fun i => scaleD c (Z i)) F (𝓝 0) := by
    simpa [Function.comp_def,scaleD] using ((scaleD_c (s := 1) c).continuous.tendsto _).comp s.lim
  have h₂ : Tendsto (fun i => gapRatio i₀ i₁ (Z i) (ρ i)) F (𝓝 0) := by
    have hh := h₁.mul (s.gapZ_limit i₀ i₁)
    rw [zero_mul] at hh
    exact hh
  have h₃ : Tendsto (fun i => logRatioU i₀ i₁ (Z i) (ρ i)) F (𝓝 0) := by
    have hh := h₁.mul (s.relative (i₀.logUnit_c.of_le (by norm_num)))
    rw [zero_mul] at hh
    unfold logRatioU
    rw [← hm.log_eq s.axis]
    exact hh
  obtain ⟨_,hq⟩ := s.transient_ratio hm ht
  have hh := barrier_sign (u := fun i => i₀.reduced (Z i)) (v := fun i => i₁.reduced (revZ (Z i)))
    (A := fun i => originCost i₀ i₁ (Z i) (ρ i)) (C := C)
    hd hB hJ s.lim.snd_nhds.snd_nhds ht h₂ h₃ hq (by
      filter_upwards [hv,h,hz] with i hi ha he
      exact ⟨i₀.reduced_pos hi.1 hi.2.left,i₁.reduced_pos (z := revZ (Z i)) hi.1
        (by rw [revZ_zoom];exact hi.2.right),hi.2.balance _ he,ha⟩)
  filter_upwards [hh,hv,s.positive] with i hi he hp
  exact he.2.positive he.1 hp hi

end Dominant
end CrossZero.UpperArc.Peak
