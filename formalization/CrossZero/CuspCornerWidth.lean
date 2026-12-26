module

public import CrossZero.CuspCornerLog

@[expose] public section

/-! A stationary point supplies a lower bound for the distance on
the moving side, even if the other passage is about to stop. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

def cornerR (h : Pair W c v) (x : Foot) := h.R (UpperArc.swap x)

@[simp] lemma cornerR_swap (h : Pair W c v) (x : Foot) :
    cornerR h (UpperArc.swap x) = h.R x := by simp [cornerR]

lemma corner_least (h : Pair W c v) (z : Zoom) :
    least W c v h.L (cornerR h) z = min (h.pl z) (h.pr z) := by
  simp only [least,speedAt,withFoot,revZ_zoom,cornerR_swap]
  rfl

lemma width_lower {A B d V R E : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < d)
    (hv : V ≤ 2) (hr : 0 < R) (he : 1/2 ≤ E) (hl : 0 < l)
    (h : R*A-l*V*B+d*B*A*E = 0) : d*A ≤ 4*l := by
  have h₁ := mul_le_mul_of_nonneg_left he (mul_pos (mul_pos hd hb) ha).le
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hl.le) hb.le
  apply le_of_mul_le_mul_right _ hb
  linarith only [h₁,h₂,h,mul_pos hr ha]

structure Stationary (h : Pair W c v) (z : Zoom) : Prop where
  valid : h.valid z
  left : 0 < h.pl z
  right : 0 < h.pr z
  zero : h.num z = 0
  bound : scaleD c z*h.pl z ≤ 4*distanceTo h (zoom z)

lemma stationary (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), h.valid z →
      deriv ((UpperArc.field c z).D 1) (h.Q (zoom z)) = 0 → Stationary h z := by
  have ht := Pair.zoom_t hd hk ha
  filter_upwards [h.key hd hk ha,ht.eventually h.r_motion,
    ht.eventually (h.E_c.continuousAt.eventually (lt_mem_nhds
      (h.E0.trans_gt (show (1:ℝ)/2 < 1 by norm_num)))),
    ht.eventually (h.V_c.continuousAt.eventually (gt_mem_nhds
      (h.V0.trans_lt one_lt_two)))] with z hi hr he hv hz hh
  obtain ⟨h₀,hd',hm,hl,hg⟩ := hi hz
  have hs := pow_pos (mul_pos h.scale hz.1.1) 2
  have hu := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd' hm) hl) hg
  have hp : 0 < h.action z z.2.2 :=
    div_pos (div_pos_of_neg_of_neg (by norm_num) hu) hs
  have hn := (mul_eq_zero.mp (h₀.symm.trans hh)).resolve_left hp.ne'
  exact ⟨hz,hl,hg,hn,width_lower hl hg hs hv.le (hr hz.1.2.2).1.speed he.le
    (sub_pos.mpr (max_lt_iff.mp hz.1.2.2).2) hn⟩

lemma Stationary.distance (hs : Stationary h z) : 0 < distanceTo h (zoom z) :=
  sub_pos.mpr (max_lt_iff.mp hs.valid.1.2.2).2

lemma Stationary.weak (hs : Stationary h z) :
    0 < least W c v h.L (cornerR h) z ∧
    least W c v h.L (cornerR h) z*scaleD c z ≤ 4*distanceTo h (zoom z) := by
  rw [corner_least,mul_comm]
  exact ⟨lt_min hs.left hs.right,
    (mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _)).trans hs.bound⟩

end CrossZero.Cusp
