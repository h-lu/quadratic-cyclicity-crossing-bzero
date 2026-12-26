module

public import CrossZero.CuspCornerPrior

@[expose] public section

/-! The threshold for the infinite end is strict at each fixed
positive base. A remaining boundary limit must be at the moving root,
with vanishing left reduced speed. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}
open Peak (atTime)

lemma Stationary.positive (hs : Stationary h z) (hr : 0 < h.rrate (zoom z)) :
    0 < h.G z := by
  have he : h.G z*h.pr z = h.rrate (zoom z)*h.pl z := by
    have hn := hs.zero
    rw [Pair.num,sectionN] at hn
    rw [Pair.G,Pair.E]
    linarith only [hn]
  exact pos_of_mul_pos_left (he.trans_gt (mul_pos hr hs.left)) hs.right.le

structure CornerLimit (h : Pair W c v) (z : Zoom) : Prop where
  gap : 0 ≤ distanceTo h (zoom z)
  time : 0 ≤ z.2.2
  left : 0 ≤ h.pl z
  start : 0 ≤ h.G z
  estimate : scaleD c z*h.pl z ≤ 4*distanceTo h (zoom z)

lemma corner_limit (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), ∀ (A : Record → Zoom) (I : Filter Record) [NeBot I],
      Tendsto A I (𝓝 z) → (∀ᶠ i in I, Stationary h (A i)) → CornerLimit h z := by
  have ht := Pair.zoom_t hd hk ha
  filter_upwards [(h.G_c hd hk ha).eventually (by simp),(h.pl_c hd hk ha).eventually (by simp),
    ht.eventually ((distance_c h).eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr h.r_motion)]
    with z hg hl hd' hr A I hI hz hs
  have hx := ((zoom_c (s := 1)).continuous.tendsto _).comp hz
  have hu := hd'.continuousAt.tendsto.comp hx
  have hv := hl.continuousAt.tendsto.comp hz
  refine ⟨ge_of_tendsto hu (hs.mono fun _ hi => hi.distance.le),
    ge_of_tendsto hz.snd_nhds.snd_nhds (hs.mono fun _ hi => (h.live_pos hi.valid.1.2).le),
    ge_of_tendsto hv (hs.mono fun _ hi => hi.left.le),?_,
    le_of_tendsto_of_tendsto ((((scaleD_c c (s := 1)).continuous.tendsto _).comp hz).mul hv)
      (hu.const_mul 4) (hs.mono fun _ hi => hi.bound)⟩
  apply ge_of_tendsto (hg.continuousAt.tendsto.comp hz)
  filter_upwards [hs,hx.eventually hr] with i hi hh
  exact (hi.positive (hh hi.valid.1.2.2).1.speed).le

structure CornerBoundary (h : Pair W c v) (z : Zoom) : Prop where
  pos : 0 < z.2.2
  le : h.edgeTime z ≤ z.2.2
  stop : z.2.2 = h.edgeTime z → h.pl z = 0
  lower : (zoom z).1.g < 0 → 0 < h.edgeTime z
  sign : 0 < h.edgeTime z → z.2.1.k < 0

lemma corner_boundary (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < z.1 → 0 < (zoom z).1.m → (zoom z).1.a = 1 →
      Realization.Row (UpperArc.field c z) → CornerLimit h z → CornerBoundary h z := by
  have ht := (Pair.zoom_t hd hk ha).fst_nhds
  filter_upwards [ht.eventually h.initial_zoom,ht.eventually h.e.signed,
    ht.eventually h.e.measure_pos] with z hi hs hw hp hm ht' hrow h₀
  have hn (hu : h.edgeTime z ≤ 0) : 0 ≤ (UpperArc.field c z).k := by
    rw [← actual_zoom]
    exact mul_nonneg (sq_nonneg _) (neg_nonpos.mp (hs.trans_le
      (mul_nonpos_of_nonpos_of_nonneg hu hw.le)))
  have hl : h.edgeTime z ≤ z.2.2 := sub_nonneg.mp h₀.gap
  refine ⟨h₀.time.lt_of_ne ?_,hl,?_,?_,fun hu => neg_pos.mp (hs.trans_gt (mul_pos hu hw))⟩
  · intro he
    have hv := (hi z rfl ht' hm).2.mpr (hrow.threshold (hn (hl.trans he.ge))).2
    rw [show atTime z 0 = z by rw [he];rfl] at hv
    exact hv.not_ge h₀.start
  · intro he
    have hv : distanceTo h (zoom z) = 0 := sub_eq_zero.mpr he
    have hu := h₀.estimate
    rw [hv,mul_zero] at hu
    exact le_antisymm (nonpos_of_mul_nonpos_right hu (pow_pos (mul_pos h.scale hp) _)) h₀.left
  intro hg
  by_contra! hu
  have hB := (hrow.threshold (hn hu)).1
  rw [← actual_zoom] at hB
  exact hB.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hg.le)

end CrossZero.Cusp
