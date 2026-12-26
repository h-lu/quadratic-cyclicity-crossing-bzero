module

public import CrossZero.CornerRest
public import CrossZero.PeakBalance

@[expose] public section

/-! The drift is a small linear combination of the two defects
with coefficients independent of the position of the turn. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}
variable {ι : Type*} {F : Filter ι} {Y : ι → Data}
open Peak (signedPart signedPart_t signedPart_mul)

lemma absorb (hc : 0 < c) (ht : Controlled F c G₀ A₀ Y) :
    ∃ d e : ι → ℝ, Tendsto d F (𝓝 0) ∧ Tendsto e F (𝓝 0) ∧
      ∀ᶠ i in F, (Y i).2 = (Y i).1.2*d i + (Y i).1.1.2*e i ∧
        ((Y i).1.2 ≠ 0 ∨ (Y i).1.1.2 ≠ 0) := by
  obtain ⟨hl,hd⟩ := ht
  have hs : Tendsto (fun i => c*rad (Y i).1) F (𝓝 0) := by
    have h : Tendsto (fun i => rad (Y i).1) F (𝓝 0) :=
      hl.fst_nhds.fst_nhds.fst_nhds.fst_nhds.fst_nhds.fst_nhds
    simpa only [mul_zero] using h.const_mul c
  have he : ∀ᶠ i in F, 0 < size (Y i).1 ∧ |(Y i).2| ≤ c*rad (Y i).1*size (Y i).1 := by
    filter_upwards [hd,hl.eventually (chartZ_defect hc 1 0 0 G₀ A₀),
      hs.eventually (gt_mem_nhds zero_lt_one)] with i hh hi hl
    obtain ⟨hm,hx⟩ := hh
    have hh' := hx.simple
    rw [hi hm] at hh'
    exact control (mul_pos hc hm) hl.le hh'.1 hh'.2
  let u := fun i => (Y i).2/size (Y i).1
  have hu : Tendsto u F (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [he] with i hi
    unfold u
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hi.1]
    exact (div_le_iff₀ hi.1).mpr hi.2
  have ha : Tendsto (fun i => (Y i).1.1.1.2) F (𝓝 1) :=
    hl.fst_nhds.fst_nhds.fst_nhds.snd_nhds
  refine ⟨fun i => signedPart (Y i).1.2 (u i),
    fun i => (Y i).1.1.1.2*signedPart (coef (Y i).1) (u i),signedPart_t hu,?_,?_⟩
  · simpa using ha.mul (signedPart_t (x := fun i => coef (Y i).1) hu)
  filter_upwards [he] with i hi
  constructor
  · rw [signedPart_mul,← mul_assoc,mul_comm (Y i).1.1.2,
      show (Y i).1.1.1.2*(Y i).1.1.2 = coef (Y i).1 from rfl,signedPart_mul,← add_mul]
    exact (mul_div_cancel₀ (Y i).2 hi.1.ne').symm
  by_contra! he'
  have h := hi.1
  simp [Center.size,coef,he'.1,he'.2] at h

abbrev Mix := ℝ × ℝ × ℝ × ℝ
def unitMix : Mix := (0,0,1,1)

def Solves (y : Data) (m : Mix) :=
  y.2 = y.1.2*m.1 + y.1.1.2*m.2.1 ∧
  y.1.2 = h.R₀ y*m.2.2.1 - y.1.1.2*m.2.2.2 ∧
  (h.R₀ y ≠ 0 ∨ y.1.1.2 ≠ 0)

lemma Solves.time {h : Pair W c v} {m : Mix} (s : h.Solves y m) (t : ℝ) :
    h.Solves (adjustTime y t) m := s

end Pair
end CrossZero.UpperArc.Corner
