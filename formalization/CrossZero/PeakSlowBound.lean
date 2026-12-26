module

public import CrossZero.PeakBarrier

@[expose] public section

/-! A uniform logarithmic barrier at the actual entrance with bounded
slow data. This is the estimate needed at a zero of the comparison. -/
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


def StrongCost (F : Filter ι) (Z : ι → Zoom) (ρ : ι → ℝ)
    (f : Shot w c v a J) (g : Shot w c v (-a) J) :=
  ∃ d < 0, ∃ B > 0, ∃ C : ℝ, ∀ᶠ i in F, originCost f g (Z i) (ρ i) ≤ d ∧
    B*originCost f g (Z i) (ρ i) - Real.log (f.reduced (Z i)) ≤ C ∧
    B*originCost f g (Z i) (ρ i) - Real.log (g.reduced (revZ (Z i))) ≤ C

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

lemma bounded_cost (hm : Match i₀ i₁) (hM : Fits M p.a (-1)) (h₀ : p.m = 1)
    (h₁ : ∀ᶠ i in F, (Z i).2.1.m = 1)
    (hv : ∀ᶠ i in F, 0 < (Z i).1 ∧ Both i₀ i₁ (zoom (Z i))) :
    StrongCost F Z ρ i₀ i₁ := by
  obtain ⟨y,hy⟩ := anchor p
  let l := y-1
  have hl : 0 < l := sub_pos.mpr hy.1
  obtain ⟨B,hB,hb⟩ := s.sweep hm h₀ hl.le hv
  obtain ⟨ha,_,he⟩ := s.feet hm
  have ht := ha.add (tendsto_const_nhds (x := l))
  rw [show 1+l = y from add_sub_cancel _ _] at ht
  obtain ⟨d,hd,hf⟩ := s.anchor_limit i₀ i₁ hM h₀
    ((hv.mono fun _ hi => hi.1).and h₁) hy ht
    (R := fun i => i₁.L (swap (zoom (Z i)))+l) (by simp only [add_sub_add_right_eq_sub];exact he)
  have hu : Tendsto (fun i => normalizedCost i₀ i₁ (Z i) (ρ i) l) F (𝓝 d) := by
    simp only [normalizedCost,Shot.costAt,Shot.moved,revZ_zoom]
    exact hf
  have ha' : Tendsto (fun i => i₀.moved (Z i) l) F (𝓝 (0,p,y)) :=
    s.lim.fst_nhds.prodMk_nhds (s.lim.snd_nhds.fst_nhds.prodMk_nhds ht)
  have hy' := hy.2.1.1
  have hc := (Shot.capacity_near s.drift s.force i₀ hy'.le).continuousAt.tendsto.comp ha'
  have hp : 0 < capacity w c v (0,p,y) := by
    rw [capacity,w.reduced_zero (Nat.succ_pos _)]
    exact mul_pos hy' (by simpa only [leading,h₀,one_mul,quadratic] using
      ((ordinary_iff p y).mp hy.2.1).2 y le_rfl)
  let C := B*d - Real.log (capacity w c v (0,p,y)) + Real.log 1 + 1
  have hC := ((hu.const_mul B).sub (hc.log hp.ne')).add (ha.log one_ne_zero)
  have hg := (s.denominators hm).2.2
  have h₂ : 0 < 2*p.m := by rw [h₀];norm_num
  have hd' : d < d/2 := by linarith
  refine ⟨d/2,by linarith,B,hB,C,?_⟩
  filter_upwards [hb,hv,s.positive,hu.eventually (gt_mem_nhds hd'),
    hC.eventually (gt_mem_nhds (lt_add_one _)),hg.eventually (lt_mem_nhds h₂)]
    with i ⟨h₃,h₄⟩ hh hρ h₅ h₆ h₇
  have h₈ := i₀.reduced_pos hh.1 hh.2.left
  have h₉ := Real.log_le_log h₈ (sub_pos.mp ((div_pos_iff_of_pos_right hρ).mp h₇)).le
  have h₁₀ := hh.2.left.good.sign
  rw [Shot.capAt_zero,Real.log_mul h₁₀.ne' h₈.ne'] at h₄
  change B*normalizedCost i₀ i₁ (Z i) (ρ i) l-Real.log (i₀.capAt (Z i) l)+
    Real.log (i₀.L (zoom (Z i))) < C at h₆
  exact ⟨h₃.trans h₅.le,by linarith,by linarith⟩

end Dominant
end CrossZero.UpperArc.Peak
