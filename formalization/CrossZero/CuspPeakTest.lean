module

public import CrossZero.CuspPeakUpper

@[expose] public section

/-! The logarithmic comparison and the displacement used in the
rank test agree with the physical functions on a full neighbourhood. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {K : Set BasePoint} {N J : ℕ} {b : Chart K (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

lemma peak_test (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), Both f g x → ∀ d,
      CompareAt c d f.top (closing w c v f.L g.L) (balance w c v d f.L g.L (peakU f g)) x := by
  filter_upwards [continuousAt_fst.eventually (f.e.smooth.eventually (by simp))] with x hx h d
  refine ⟨?_,h.near.mono fun _ hi => hi.value,h.near.mono fun _ hi => hi.comparison d⟩
  have he : ContDiffAt ℝ 1 (fun y : Foot => f.e.E y.1) x :=
    (hx.of_le (by norm_num : (1:ℕ∞ω) ≤ 16)).comp x contDiffAt_fst
  have hm := h.left.good.valid.ready.ratio
  have hc := f.exit.scale
  have hs : ContDiffAt ℝ 1 (fun y : Foot => y.2 ^ J) x := by fun_prop
  have ht : ContDiffAt ℝ 1 (fun y : Foot => (c*y.1.m)^2) x := by
    unfold Settings.m;fun_prop
  have hh := (he.sub hs).div ht (pow_pos (mul_pos hc hm) 2).ne'
  exact hh.differentiableAt one_ne_zero

lemma peak_pass (h : Both f g (zoom z)) (hr : 0 < z.1) : Passage b c f.L g.L z := by
  have hm : 0 < z.2.1.m :=
    pos_of_mul_pos_right h.left.good.valid.ready.ratio hr.le
  refine ⟨⟨hr,hm,h.left.good.sign,?_⟩,⟨hr,hm,?_,?_⟩⟩
  · rw [largeEntry_eq];exact h.left.openAt
  · change 0 < g.L (zoom (revZ z))
    rw [revZ_zoom];exact h.right.good.sign
  rw [largeEntry_eq]
  have hh := h.right.openAt
  rw [← revZ_zoom] at hh
  exact hh

lemma peak_estimate (hd : p.δ = 0) (hk : p.k = -1) (hz : Tendsto Z F (𝓝 (0,p,0)))
    {f : Shot w c v p.a J} {g : Shot w c v (-p.a) J}
    (hb : ∀ᶠ i in F, 0 < (Z i).1 ∧ Both f g (zoom (Z i)))
    (hl : Tendsto (fun i => least w c v f.L g.L (Z i)*scaleD c (Z i)*Real.log (Z i).2.2)
      F (𝓝 0)) : Estimate w c v f.L g.L (peakU f g) F Z := by
  have hj : Joined w c v p.a p.k f.L g.L := by rw [hk];exact peak_joined f g
  have hp : 0 < f.L (atLimit p.a p.k,0) := by rw [hk];exact f.Lp
  have hq : 0 < g.L (atLimit p.flip.a p.flip.k,0) := by rw [Settings.flip_k,hk];exact g.Lp
  have hu : ContDiffAt ℝ 1 (peakA f g) (atLimit p.a p.k,0) := by rw [hk];exact peakA_c f g
  have hv : ContDiffAt ℝ 1 (peakB f g) (atLimit p.a p.k,0) := by rw [hk];exact peakB_c f g
  obtain ⟨M,hM⟩ := least_lim hj.left hj.right hd hz hj.L.continuousAt hj.R'.continuousAt
    hj.L₀ hj.R₀
  exact ⟨hb.mono fun _ hi => peak_pass hi.2 hi.1,fun _ ht => pos_rel hd hz ht hj.L hp,
    fun _ ht => pos_rel (by simp [hd]) (rev_lim hz) ht hj.R' hq,
    fun _ ht => log_tiny hz hd hu hv hM hl J ht⟩

lemma peak_rank [NeBot F] (h : Ratios F Z ρ p 1 r)
    {f : Shot w c v p.a J} {g : Shot w c v (-p.a) J} (hm : Match f g)
    (hb : ∀ᶠ i in F, 0 < (Z i).1 ∧ Both f g (zoom (Z i)))
    (hn : ∀ᶠ i in F, numerator f g (Z i) = 0) :
    ∀ᶠ i in F, Rank (base (UpperArc.field c (Z i)))
      (vars (UpperArc.field c (Z i)) (f.top (zoom (Z i)))) := by
  have hp : ∀ᶠ i in F, 0 < (Z i).2.2 := hb.mono fun _ hi => hi.2.left.good.time
  have hl := weighted_log h hm hp hb hn
  have hj : Joined w c v p.a p.k f.L g.L := by rw [h.force];exact peak_joined f g
  have ht := zoom_lim h.lim h.drift
  rw [h.force] at ht
  refine (peak_estimate h.drift h.force h.lim hb hl).rank hj h.drift h.lim ?_
  filter_upwards [ht.eventually (peak_test f g),hb] with i hi he
  exact hi he.2 _

end CrossZero.Cusp
