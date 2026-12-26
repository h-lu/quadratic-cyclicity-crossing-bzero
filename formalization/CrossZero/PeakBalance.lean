module

public import CrossZero.PeakOdd
public import CrossZero.OrientationField

@[expose] public section

/-! Use the small physical drift as a linear combination of the
two odd displacements with both coefficients tending to zero. -/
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

structure Balanced (F : Filter ι) (X : ι → Data) (a G A : ℝ) : Prop where
  lim : Tendsto X F (𝓝 (origin a (-1) 0 G A,0))
  rad : ∀ᶠ i in F, 0 < Center.rad (X i).1
  size : ∀ᶠ i in F, 0 < Center.size (X i).1
  small : Tendsto (fun i => (X i).2/Center.size (X i).1) F (𝓝 0)

theorem balanced (hc : 0 < c) (ht : Tendsto X F (𝓝 (origin a (-1) 0 G A,0)))
    (hr : ∀ᶠ i in F, 0 < rad (X i).1)
    (hd : ∀ᶠ i in F, 0 < (field c (chartZ c (X i))).phaseDefect ∧
      |(X i).2| ≤ (field c (chartZ c (X i))).phaseDefect) :
    Balanced F X a G A := by
  have hs : Tendsto (fun i => c*rad (X i).1) F (𝓝 0) := by
    have h : Tendsto (fun i => rad (X i).1) F (𝓝 0) :=
      ((rad_c (n := 1)).continuous.tendsto (origin a (-1) 0 G A)).comp (continuousAt_fst.tendsto.comp ht)
    simpa only [mul_zero] using h.const_mul c
  have he : ∀ᶠ i in F, 0 < size (X i).1 ∧ |(X i).2| ≤ c*rad (X i).1*size (X i).1 := by
    filter_upwards [hr,hd,ht.eventually (chartZ_defect hc a (-1) 0 G A),
      hs.eventually (gt_mem_nhds zero_lt_one)] with i hm hh hi hl
    rw [hi hm] at hh
    exact control (mul_pos hc hm) hl.le hh.1 hh.2
  refine ⟨ht,hr,he.mono fun _ hi => hi.1,squeeze_zero_norm' ?_ hs⟩
  filter_upwards [he] with i hi
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hi.1]
  exact (div_le_iff₀ hi.1).mpr hi.2

def signedPart (x u : ℝ) := if 0 ≤ x then u else -u

lemma signedPart_mul (x u : ℝ) : x*signedPart x u = |x| *u := by
  unfold signedPart
  split
  next h => rw [abs_of_nonneg h]
  next h => rw [abs_of_neg (not_le.mp h),neg_mul,mul_neg]

lemma signedPart_t {x u : ι → ℝ} (ht : Tendsto u F (𝓝 0)) :
    Tendsto (fun i => signedPart (x i) (u i)) F (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ?_) (by simpa using ht.norm : Tendsto (fun i => ‖u i‖) F (𝓝 0))
  unfold signedPart
  split <;> simp

namespace Balanced
variable (s : Balanced F X a G A)
include s

lemma absorb :
    ∃ d e : ι → ℝ, Tendsto d F (𝓝 0) ∧ Tendsto e F (𝓝 0) ∧
      ∀ᶠ i in F, (X i).2 = (X i).1.2*d i + coef (X i).1*e i := by
  let u (i : ι) := (X i).2/Center.size (X i).1
  refine ⟨fun i => signedPart (X i).1.2 (u i),fun i => signedPart (coef (X i).1) (u i),
    signedPart_t s.small,signedPart_t s.small,?_⟩
  filter_upwards [s.size] with i hi
  rw [signedPart_mul,signedPart_mul,← add_mul]
  exact (mul_div_cancel₀ (X i).2 hi.ne').symm

lemma remove {R : Data → ℝ} {l m : ℝ}
    (h : Coeffs R (origin a (-1) 0 G A) l m) :
    ∃ P Q : ι → ℝ, Tendsto P F (𝓝 l) ∧ Tendsto Q F (𝓝 m) ∧
      ∀ᶠ i in F, R (X i) = (X i).1.2*P i+coef (X i).1*Q i := by
  obtain ⟨P,Q,H,hP,hQ,hH,hp,hq,he⟩ := h
  obtain ⟨d,e,hd,hh,hc⟩ := s.absorb
  refine ⟨fun i => P (X i)+d i*H (X i),fun i => Q (X i)+e i*H (X i),?_,?_,?_⟩
  · simpa only [Function.comp_def,hp,zero_mul,add_zero] using
      (hP.tendsto.comp s.lim).add (hd.mul (hH.tendsto.comp s.lim))
  · simpa only [Function.comp_def,hq,zero_mul,add_zero] using
      (hQ.tendsto.comp s.lim).add (hh.mul (hH.tendsto.comp s.lim))
  filter_upwards [s.lim.eventually he,s.rad,hc] with i hi hr ht
  rw [hi hr,ht];ring

lemma ordinary {R : Data → ℝ} {l : ℝ}
    (h : Direct R (origin a (-1) 0 G A) l) :
    ∃ P Q : ι → ℝ, Tendsto P F (𝓝 l) ∧ Tendsto Q F (𝓝 1) ∧
      ∀ᶠ i in F, R (X i) = (X i).1.2*P i+(X i).1.1.2*Q i := by
  obtain ⟨P,Q,H,hP,hQ,hH,hp,hq,he⟩ := h
  obtain ⟨d,e,hd,hh,hc⟩ := s.absorb
  have ht : Tendsto (fun i => (X i).1.1.1.2) F (𝓝 a) :=
    continuousAt_fst.fst.fst.snd.tendsto.comp s.lim
  refine ⟨fun i => P (X i)+d i*H (X i),fun i => Q (X i)+(X i).1.1.1.2*e i*H (X i),?_,?_,?_⟩
  · simpa only [Function.comp_def,hp,zero_mul,add_zero] using
      (hP.tendsto.comp s.lim).add (hd.mul (hH.tendsto.comp s.lim))
  · simpa only [Function.comp_def,hq,mul_zero,zero_mul,add_zero] using
      (hQ.tendsto.comp s.lim).add ((ht.mul hh).mul (hH.tendsto.comp s.lim))
  filter_upwards [s.lim.eventually he,s.rad,hc] with i hi hr hδ
  rw [hi hr,hδ,coef];ring

end Balanced
end CrossZero.UpperArc.Peak
