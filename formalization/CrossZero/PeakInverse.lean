module

public import CrossZero.PeakBalance

@[expose] public section

/-! Uniform signed endpoint tests and inversion of the odd
endpoint matrix. These coefficients are fixed along a fibre. -/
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

def Polar (G L R : ℝ) :=
  (0 ≤ L → 0 ≤ R → 0 < G) ∧ (L ≤ 0 → R ≤ 0 → G < 0)

lemma polar_of_linear {a G A l r u v : ℝ}
    (hs : 0 < |A|+|a*G|) (hl : l < 0) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) :
    Polar G (A*l+G*u) (A*r+G*v) := by
  have hn : G ≠ 0 ∨ A ≠ 0 := by
    by_contra! h
    simp [h.1,h.2] at hs
  constructor
  · intro h₁ h₂
    by_contra! hh
    have hA : A ≤ 0 := nonpos_of_mul_nonneg_left
      (by linarith [mul_nonpos_of_nonpos_of_nonneg hh hu.le] : 0 ≤ A*l) hl
    have hB : 0 ≤ A := nonneg_of_mul_nonneg_left
      (by linarith [mul_nonpos_of_nonpos_of_nonneg hh hv.le] : 0 ≤ A*r) hr
    have h := le_antisymm hA hB
    rw [h,zero_mul,zero_add] at h₁
    exact hn.elim (fun hg => hg (le_antisymm hh (nonneg_of_mul_nonneg_left h₁ hu))) (· h)
  · intro h₁ h₂
    by_contra! hh
    have hA : 0 ≤ A := nonneg_of_mul_nonpos_left
      (by linarith [mul_nonneg hh hu.le] : A*l ≤ 0) hl
    have hB : A ≤ 0 := nonpos_of_mul_nonpos_left
      (by linarith [mul_nonneg hh hv.le] : A*r ≤ 0) hr
    have h := le_antisymm hB hA
    rw [h,zero_mul,zero_add] at h₁
    exact hn.elim (fun hg => hg (le_antisymm (nonpos_of_mul_nonpos_left h₁ hu) hh)) (· h)

abbrev InverseData := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)
def inverseAt (a : ℝ) : InverseData :=
  ((1/(pos a+pos (-a)),0),(a*pos (-a)/(pos a+pos (-a)),1),(0,0))

def Solves (f : Shot w c v a J) (g : Shot w c v (-a) J) (x : Data) (u : InverseData) :=
  x.1.2 = endDiff f g x*u.1.1 + endOdd f x*u.1.2 ∧
  coef x.1 = endDiff f g x*u.2.1.1 + endOdd f x*u.2.1.2 ∧
  x.2 = x.1.2*u.2.2.1 + coef x.1*u.2.2.2

namespace Balanced
variable (s : Balanced F X a G A)
include s

theorem polar (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ i in F, Polar (X i).1.1.2 (f.endL (X i)) (g.endR (X i)) := by
  obtain ⟨l,u,hl,hu,he⟩ := s.ordinary (f.directL G A)
  obtain ⟨r,j,hr,hj,hv⟩ := s.ordinary (g.directR G A)
  filter_upwards [he,hv,s.size,hl.eventually (gt_mem_nhds (neg_lt_zero.mpr (pos_pos _))),
    hr.eventually (lt_mem_nhds (pos_pos _)),hu.eventually (lt_mem_nhds zero_lt_one),
    hj.eventually (lt_mem_nhds zero_lt_one)] with i h₁ h₂ hs hl' hr' hu' hj'
  rw [h₁,h₂]
  exact polar_of_linear (a := (X i).1.1.1.2) hs hl' hr' hu' hj'

theorem solve (h : Match f g) :
    ∃ U : ι → InverseData, Tendsto U F (𝓝 (inverseAt a)) ∧
      ∀ᶠ i in F, Solves f g (X i) (U i) := by
  obtain ⟨l,u,hl,hu,he⟩ := s.remove (endDiff_coeffs h G A)
  obtain ⟨r,j,hr,hj,hv⟩ := s.remove (endOdd_coeffs f G A)
  obtain ⟨d,e,hd,hε,hδ⟩ := s.absorb
  let det (i : ι) := l i*j i-r i*u i
  have ht : Tendsto det F (𝓝 (pos a+pos (-a))) := by
    simpa only [mul_one,mul_zero,_root_.sub_zero] using (hl.mul hj).sub (hr.mul hu)
  have hp := add_pos (pos_pos a) (pos_pos (-a))
  refine ⟨fun i => ((j i/det i,-u i/det i),(-r i/det i,l i/det i),(d i,e i)),?_,?_⟩
  · have h₁ := hj.div ht hp.ne'
    have h₂ := hu.neg.div ht hp.ne'
    have h₃ := hr.neg.div ht hp.ne'
    have h₄ := hl.div ht hp.ne'
    rw [neg_zero,zero_div] at h₂
    rw [neg_neg] at h₃
    rw [div_self hp.ne'] at h₄
    exact (h₁.prodMk_nhds h₂).prodMk_nhds ((h₃.prodMk_nhds h₄).prodMk_nhds
      (hd.prodMk_nhds hε))
  filter_upwards [he,hv,hδ,ht.eventually (eventually_ne_nhds hp.ne')] with i h₁ h₂ h₃ hn
  refine ⟨?_,?_,h₃⟩ <;> dsimp only <;> rw [h₁,h₂] <;> field_simp <;> unfold det <;> ring

end Balanced
end CrossZero.UpperArc.Peak
