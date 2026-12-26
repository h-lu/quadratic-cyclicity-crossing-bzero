module

public import CrossZero.CuspIntegralLower

@[expose] public section

/-! Uniform estimate in the common coordinates of both upper charts,
including their corners m=0 and y=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}

lemma entry_pos (h : b.OpenPath c z) :
    0 < (zoom z).1.m ∧ 0 < largeEntry z :=
  ⟨mul_pos h.1 h.2.1,mul_pos h.1 (mul_pos h.2.1 h.2.2.1)⟩

lemma entry_full (b : Chart K (n+1)) (hc : 0 < c) (hm : 0 < (zoom z).1.m)
    (hy : 0 < z.2.2) : b.full c (zoom z).1 (largeEntry z) = z.1^2*b.scaled c z := by
  have hp := mul_pos hm hy
  apply mul_left_cancel₀ (sq_pos_of_pos hc).ne'
  rw [largeEntry_eq,← b.pi_full c (add_pos hm hp).ne',← foot_eq hm]
  change b.speedIn c (zoom z) = _
  rw [b.speed_scale _ _ _ hy.le,mul_pow,mul_assoc]

lemma entry_scaled (hc : 0 < c) (h : b.OpenPath c z) (hu : largeEntry z < 1) :
    0 < b.scaled c z := by
  obtain ⟨hm,hp⟩ := entry_pos h
  have hh := full_pos hc hm.le hp (h.2.2.2 _ (left_mem_Icc.mpr hu.le))
  rw [entry_full b hc hm h.2.2.1] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

def costJet (b : Chart K (n+1)) (c θ : ℝ) (z : Zoom) :=
  deriv (fun t => b.cost c (shift (zoom z).1 θ t) (largeEntry z) 1) 0

lemma integral_margin (b : Chart K (n+1)) (hc : 0 < c) (hd : p.δ = 0) (hy : 0 ≤ y) :
    ∃ C > 0, ∀ᶠ v : ℝ × Zoom in 𝓝 (0,0,p,y), b.OpenPath c v.2 →
      C ≤ scaleD c v.2*v.2.1*b.scaled c v.2*costJet b c v.1 v.2 := by
  let w : Zoom := (0,p,y)
  let endU (z : Zoom) := z.2.1.m*z.2.2 + b.scaled c z
  have he : ContinuousAt endU w :=
    (continuousAt_snd.fst.fst.fst.mul continuousAt_snd.snd).add
      (b.scaled_c c hy 0 p).continuousAt
  obtain ⟨C,hC⟩ := exists_gt (max 0 (3*endU w-p.b))
  have hl : ContinuousAt (fun z : Zoom => 3*endU z-z.2.1.b) w :=
    (he.const_mul 3).sub continuousAt_snd.fst.snd.fst.snd
  have h₁ : ContinuousAt (fun z => z.1*endU z) w := continuousAt_fst.mul he
  have h₂ : ContinuousAt largeEntry w := by unfold largeEntry Settings.m;fun_prop
  have hz : ContinuousAt (fun v : ℝ × Zoom => (v.1,(zoom v.2).1)) (0,w) :=
    continuousAt_fst.prodMk (((zoom_c (s := 1)).continuous.continuousAt.comp
      continuousAt_snd).fst)
  have h₃ : (zoom w).1.δ = 0 := hd
  have hs := continuous_snd.tendsto ((0:ℝ),w)
  have hC₀ := (le_max_left ..).trans_lt hC
  refine ⟨lower C,lower_pos hC₀,?_⟩
  filter_upwards [hs.eventually (hl.eventually (gt_mem_nhds ((le_max_right ..).trans_lt hC))),
    hs.eventually (h₁.eventually (gt_mem_nhds (show w.1*endU w < 1 by simp [w]))),
    hs.eventually (h₂.eventually (gt_mem_nhds (show largeEntry w < 1 by simp [w,largeEntry]))),
    hz.eventually (G_bound b c h₃),hz.snd.eventually (mild_near b c h₃)] with x ht hi hu hg hm h
  obtain ⟨hm',hl'⟩ := entry_pos h
  refine cost_lower hc hm' ⟨hl',hu⟩ h.2.2.2 (hm hm')
    (fun u h' => hg _ ⟨hl'.le.trans h'.1,h'.2⟩ hm') h.1 (entry_scaled hc h hu)
    (entry_full b hc hm' h.2.2.1) ?_ hC₀ ?_
  · rw [largeEntry,← mul_add]
    exact hi.le
  have h₄ := mul_lt_mul_of_pos_right ht h.1
  change (3*(x.2.2.1.m*x.2.2.2+b.scaled c x.2)-x.2.2.1.b)*x.2.1 < C*x.2.1 at h₄
  rw [largeEntry,zoom,Settings.stretch_b]
  linarith

end CrossZero.Cusp
