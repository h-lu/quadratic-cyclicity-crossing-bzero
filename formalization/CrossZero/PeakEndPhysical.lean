module

public import CrossZero.PeakEndSign
public import CrossZero.PeakFar
public import CrossZero.BandUniform

@[expose] public section

/-! Restore the normalized endpoint signs to the original field,
including zero tilt. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}


variable {β γ m : ℝ}

open Center

lemma chartZ_gap {x : Data} (h : OK c x.1.1.1.1) :
    (UpperArc.field c (chartZ c x)).B - Bstar (UpperArc.field c (chartZ c x)).k =
      scale c x ^ 2 * x.1.1.2 := by
  rw [← actual_zoom,chartZ,raw_eq]
  change c^2*(rad x.1^2*x.1.1.2+star c x.1.1.1.1)-Bstar (coeff c x.1.1.1.1) = _
  rw [← star_eq h,Center.scale]
  ring

namespace Limit
variable (s : Limit F P h u a)
include s

lemma star_negative : ∀ᶠ i in F, Bstar (P i).k < 0 := by
  have ht : Tendsto (fun i => (P i).k) F (𝓝 0) := s.field.snd_nhds.fst_nhds
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1+4*x :=
    (show ContinuousAt (fun x : ℝ => 1+4*x) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [ht.eventually hh,ht.eventually Mixed.gain_positive,s.force_negative] with i hi hg hk
  exact neg_of_mul_neg_left ((Mixed.star_mul hi).trans_lt hk) hg.le

lemma ends_above (f : Shot w c v a J) (g : Shot w c v (-a) J)
    (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hm : ∀ᶠ i in F, h i/L i = 1)
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hr : ∀ᶠ i in F, 0 < f.endpoint (family c L h P i) ∧
      0 < g.endpoint (revZ (family c L h P i))) :
    ∀ᶠ i in F, 0 < (P i).phaseDefect → Bstar (P i).k < (P i).B := by
  let Y := family c L h P
  let X := decodeZ c ∘ Y
  have hc := f.exit.scale
  have ht := (decode_limit c a (-1) 0 β γ).comp
    (s.scale_limit c hL (tendsto_const_nhds.congr' (hm.mono fun _ hi => hi.symm)) hb hg)
  have he : chartZ c ∘ X =ᶠ[F] Y := hm.mono fun i hi => chartZ_decode c (z := Y i) hi
  have hp : ∀ᶠ i in F, 0 < rad (X i).1 ∧ UpperArc.field c (chartZ c (X i)) = P i := by
    filter_upwards [he,(represents (P := P) (h := h) hc hl).laws hc s.pos] with i hi hh
    refine ⟨hh.1,?_⟩
    rw [← hh.2.2.1]
    exact congrArg (UpperArc.field c) hi
  have ht' : Tendsto (fun i => (X i).1.1.1.1) F (𝓝 (basePt (-1) 0)) :=
    ht.fst_nhds.fst_nhds.fst_nhds.fst_nhds
  apply by_ultra_on
  intro V hV hφ
  have hX : Balanced (V : Filter ι) X a (γ- -1) (β+a) :=
    balanced hc (ht.mono_left hV) ((hp.mono fun _ hi => hi.1).filter_mono hV) (by
      filter_upwards [hp.filter_mono hV,hφ,hd.filter_mono hV] with i hi h₁ h₂
      rw [hi.2]
      exact ⟨h₁,h₂⟩)
  filter_upwards [hX.polar f g,he.filter_mono hV,hr.filter_mono hV,hp.filter_mono hV,
    (ht'.eventually (ok c (-1) 0)).filter_mono hV] with i hi h₀ h₁ h₂ h₃
  unfold Y at h₀
  rw [← h₀] at h₁
  have hg' := hi.1 h₁.1.le h₁.2.le
  rw [← h₂.2,← sub_pos,chartZ_gap (x := X i) h₃]
  exact mul_pos (pow_pos (mul_pos hc h₂.1) _) hg'

end Limit
end CrossZero.UpperArc.Peak
