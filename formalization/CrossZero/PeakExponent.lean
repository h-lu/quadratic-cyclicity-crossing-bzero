module

public import CrossZero.PeakRatios

@[expose] public section

/-! Exact normalization of the difference of the two saddle
powers and of the logarithmic derivative of the two speeds. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

def exponent (f : Shot w c v a J) (z : Zoom) := f.u.expo (zoom z).1
def gapZ (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  gap f g (zoom z).1

lemma gapZ_eq (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :
    gapZ f g z = exponent g (revZ z) - exponent f z := by
  rw [gapZ,gap,exponent,exponent,revZ_zoom];rfl

lemma W_at (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :
    W f g (atTime z 0) = gapZ f g z := W_zero f g _ _

namespace Ratios
variable (s : Ratios F Z ρ p j r)
include s

lemma point_limit : Tendsto (fun i => (zoom (Z i)).1) F (𝓝 (ref p.a)) := by
  have ht := (zoom_c (s := 1)).continuous.continuousAt.tendsto.comp s.lim
  rw [Shot.zoom0 s.drift s.force] at ht
  exact continuousAt_fst.tendsto.comp ht

lemma drag_limit (f : Shot w c v p.a J) :
    Tendsto (fun i => drag c (zoom (Z i)).1 (f.e.E (zoom (Z i)).1)/ρ i) F (𝓝 j) := by
  let P (i : ι) := (zoom (Z i)).1
  have hE : Tendsto (fun i => f.e.E (P i)) F (𝓝 1) := by
    rw [← f.e.atRef];exact f.e.smooth.continuousAt.tendsto.comp s.point_limit
  have hm : Tendsto (fun i => (P i).m) F (𝓝 0) :=
    continuousAt_fst.fst.tendsto.comp s.point_limit
  have hg : Tendsto (fun i => (P i).g) F (𝓝 0) :=
    continuousAt_snd.snd.fst.tendsto.comp s.point_limit
  obtain ⟨β,hβ⟩ := s.slow
  have hr : Tendsto (fun i => (Z i).1) F (𝓝 0) := continuousAt_fst.tendsto.comp s.lim
  have hb : Tendsto (fun i => Peak.b c (P i)/ρ i) F (𝓝 0) := by
    have h₀ := (((hm.const_mul c).mul_const c).mul hr).mul hβ
    simp only [mul_zero,zero_mul] at h₀
    apply h₀.congr'
    filter_upwards with i
    rw [Peak.b,show (P i).b = (Z i).1 * (Z i).2.1.b from rfl]
    ring
  have hd : Tendsto (fun i => d c (P i)/ρ i) F (𝓝 0) := by
    have h₀ := ((hm.const_mul c).pow 3).mul s.small
    simp only [mul_zero] at h₀
    apply h₀.congr'
    filter_upwards with i
    rw [d,show (P i).δ = (Z i).2.1.δ from rfl]
    ring
  have hB : Tendsto (fun i => B c (P i)) F (𝓝 0) := by simpa [B] using hg.const_mul (c^2)
  have h₀ := (s.tilt.add (hb.div hE one_ne_zero)).sub
    ((((hB.const_mul 2).const_add 1).mul hd).div (hE.pow 2) (by norm_num))
  simp only [mul_zero,zero_div,add_zero,_root_.sub_zero] at h₀
  apply h₀.congr'
  filter_upwards with i
  change _ = drag c (P i) (f.e.E (P i))/ρ i
  simp only [Pi.div_apply]
  rw [drag,show (P i).a = (Z i).2.1.a from rfl]
  ring

lemma gapZ_limit (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    Tendsto (fun i => gapZ f g (Z i)/ρ i) F (𝓝 (j*(pos p.a+pos (-p.a)))) := by
  have hm := f.multiplier_c.continuousAt.tendsto.comp s.point_limit
  rw [f.multiplier₀] at hm
  apply ((s.drag_limit f).mul hm).congr'
  filter_upwards [s.point_limit.eventually (gap_exact f g)] with i hi
  rw [gapZ,hi,Function.comp_apply];ring

lemma W_div [NeBot F] (h : Match i₀ i₁) :
    ∃ q : ι → ℝ → ℝ, Lift F 2 q (j*(pos p.a+pos (-p.a))) ∧
      ∀ᶠ i in F, ∀ t, W i₀ i₁ (atTime (Z i) t) = ρ i*q i t := by
  obtain ⟨q,⟨l,hq⟩,he⟩ := s.divide (W_c s.drift s.force i₀ i₁)
    (fun ha _ hz => (h.equal ha hz).1)
  have hu : l = j*(pos p.a+pos (-p.a)) := by
    apply tendsto_nhds_unique hq.zero
    apply (s.gapZ_limit i₀ i₁).congr'
    filter_upwards [s.positive,he] with i hi hv
    rw [← W_at,hv,mul_div_cancel_left₀ _ hi.ne']
  exact ⟨q,hu ▸ hq,he⟩

end Ratios
end CrossZero.UpperArc.Peak
