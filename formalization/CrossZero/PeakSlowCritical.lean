module

public import CrossZero.PeakSlowFar

@[expose] public section

/-! The boundary slow double root also gives a strict upper
bound. The argument uses actual divergence at the obstruction. -/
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


lemma Shot.near_data (j : Shot w c v p.a J) (hs : b.Slow c) (hk : p.k = -1)
    (hd : p.δ = 0) : w.Near c v j.ε p 1 := by
  have he : Exit b c (atLimit p.a p.k) := by rw [hk];exact j.exit
  have hn : 0 < w.normValue c (atLimit p.a p.k) := by rw [hk];exact j.norm
  have hv : ∀ᶠ q in 𝓝 (atLimit p.a p.k), 0 < q.m → w.Valid c q j.ε := by rw [hk];exact j.valid
  exact w.near (Nat.succ_pos _) (Nat.succ_pos _) hd zero_le_one he hs hn hv j.level.1

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

lemma far_critical (hm : Match i₀ i₁) (hs : b.Slow c)
    (h₀ : p.m = 0) (hg : p.g = 1) (hb : p.b = 2) (hv : ∀ᶠ i in F, FarLive i₀ i₁ (Z i)) :
    Tendsto (fun i => costDiff i₀ i₁ (Z i)) F atBot := by
  have hl := i₀.near_data hs s.force s.drift
  have hr := Shot.near_data (p := p.flip) i₁ hs s.force (by simp [s.drift])
  have hK : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨h₁,h₂,_⟩ := s.feet hm
  have ht : Tendsto (fun i => costDiff i₀ i₁ (Z i)-correction i₀ i₁ (Z i)) F atBot :=
    (hl.critical_negative hr i₀.exit.scale hK hK h₀ s.drift hg hb zero_le_one zero_le_one
      s.lim.fst_nhds s.lim.snd_nhds.fst_nhds h₁ h₂
      (hv.mono fun _ h => ⟨h.paths.1,h.paths.2,h.2.2.1⟩)).2
  apply (ht.atBot_add ((s.correction_limit hm).mul s.scale)).congr'
  filter_upwards [s.positive] with i hi
  rw [div_mul_cancel₀ _ hi.ne',sub_add_cancel]

lemma far_bound (hm : Match i₀ i₁) (hM : Fits M p.a (-1)) (hs : b.Slow c)
    (h₀ : p.m = 0) (hg : p.g = 1) (hv : ∀ᶠ i in F, FarLive i₀ i₁ (Z i)) :
    ∃ d < 0, ∀ᶠ i in F, originCost i₀ i₁ (Z i) (ρ i) ≤ d := by
  have hb := s.far_restrict hm h₀ hv
  have hβ : 0 ≤ β := ge_of_tendsto s.scale (s.positive.mono fun _ hi => hi.le)
  rw [hg,s.slowB] at hb
  rcases (show β ≤ 2 by nlinarith).eq_or_lt with h|h
  · have hc := s.far_critical hm hs h₀ hg (s.slowB.trans h) hv
    refine ⟨-1,by norm_num,?_⟩
    filter_upwards [s.positive,s.scale.eventually (gt_mem_nhds (lt_add_one β)),
      hc.eventually (eventually_lt_atBot (-(β+1)))] with i hi hh he
    rw [costDiff_eq,div_le_iff₀ hi]
    linarith
  have ht : |β| < 2 := by rwa [abs_of_nonneg hβ]
  have ha := s.far_limit hm ⟨h₀,hg,s.drift,by rw [s.slowB];exact ht⟩ hM hv
  have hn : -Real.pi/Real.sqrt (4-β^2) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos)
      (Real.sqrt_pos_of_pos (Horizontal.gap_pos ht))
  obtain ⟨d,hd,hd'⟩ := exists_between hn
  exact ⟨d,hd', (ha.eventually (gt_mem_nhds hd)).mono fun _ hi => hi.le⟩

lemma far_cost (hm : Match i₀ i₁) (hM : Fits M p.a (-1)) (hs : b.Slow c)
    (h₀ : p.m = 0) (hg : p.g = 1) (hv : ∀ᶠ i in F, FarLive i₀ i₁ (Z i)) :
    StrongCost F Z ρ i₀ i₁ := by
  obtain ⟨d,hd,h⟩ := s.far_bound hm hM hs h₀ hg hv
  obtain ⟨h₁,h₂,_⟩ := s.denominators hm
  rw [show leading (p,1) = 1 by simp [leading,h₀,hg]] at h₁
  rw [show leading (p.flip,1) = 1 by simp [leading,h₀,hg]] at h₂
  have hl := (h₁.log one_ne_zero).eventually (lt_mem_nhds (show -1 < Real.log 1 by simp))
  have hr := (h₂.log one_ne_zero).eventually (lt_mem_nhds (show -1 < Real.log 1 by simp))
  refine ⟨d,hd,1,one_pos,1,?_⟩
  filter_upwards [h,hl,hr] with i hi hh he
  exact ⟨hi,by linarith,by linarith⟩

end Dominant
end CrossZero.UpperArc.Peak
