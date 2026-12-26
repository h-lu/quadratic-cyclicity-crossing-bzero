module

public import CrossZero.HorizontalScalar

@[expose] public section

/-! A positive scalar passage gives a genuine orbit segment of the
quadratic field. The entire image is strictly left of x=0. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber
variable {c t l r v ε : ℝ} {n : ℕ} {K L : Set BasePoint} {p : Settings} {b : Chart K n}

structure Strip (b : Chart K n) (c : ℝ) (p : Settings) (r ε : ℝ) : Prop where
  scale : 0 < c
  ratio : 0 < p.m
  width : 0 < ε
  domain : ∀ u ∈ Icc (0:ℝ) r, ∀ w ∈ Icc (-ε) ε, b.Valid (c,ray p u,w)
  decay : ∀ u ∈ Icc (0:ℝ) r, 1/2 < b.decay (c,ray p u)

theorem strips (b : Chart K n) (hL : IsCompact L) (hi : L ⊆ interior K) :
    ∃ ε > 0, ∀ c ∈ Ioo 0 ε, ∀ (p : Settings) (r : ℝ), 0 < p.m →
      (∀ u ∈ Icc (0:ℝ) r, ray p u ∈ L) → Strip b c p r ε := by
  have hδ : ∀ᶠ c in 𝓝 (0:ℝ), ∀ y ∈ L, 1/2 < b.decay (c,y) := by
    apply hL.eventually_forall_of_forall_eventually
    intro y _
    exact b.decay_c.continuous.continuousAt.eventually (lt_mem_nhds
      (by rw [Chart.decay_zero];norm_num))
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp ((b.valid hL hi).and
    (continuousAt_fst.eventually hδ))
  refine ⟨d/2,half_pos hd,fun c hc p r hm hr => ⟨hc.1,hm,half_pos hd,?_,?_⟩⟩
  · intro u hu w hw
    have hg : dist (c,w) (0:ℝ × ℝ) < d := by
      rw [dist_zero_right,Prod.norm_def,Real.norm_of_nonneg hc.1.le,Real.norm_eq_abs,max_lt_iff]
      exact ⟨hc.2.trans (half_lt_self hd),(abs_le.mpr hw).trans_lt (half_lt_self hd)⟩
    exact (h hg).1 _ (hr _ hu)
  · intro u hu
    have hg : dist (c,(0:ℝ)) (0:ℝ × ℝ) < d := by
      rw [dist_zero_right,Prod.norm_def,Real.norm_of_nonneg hc.1.le,norm_zero,max_lt_iff]
      exact ⟨hc.2.trans (half_lt_self hd),hd⟩
    exact (h hg).2 _ (hr _ hu)

namespace Chart

def read (b : Chart K n) (c : ℝ) (p : Settings) (u v : ℝ) :=
  plane (b.back (c,ray p u,v))

def route (b : Chart K n) (c : ℝ) (p : Settings) (l v t : ℝ) :=
  plane (b.back (b.flight c p l v t))

def clock (b : Chart K n) (c : ℝ) (p : Settings) (l v t : ℝ) :=
  (b.heightSpeed c p t)⁻¹ * (c*(b.back (b.flight c p l v t)).2.1.u)

end Chart

namespace Strip
variable (s : Strip b c p r ε)
include s

lemma sub {r' : ℝ} (h : r' ≤ r) : Strip b c p r' ε :=
  ⟨s.scale,s.ratio,s.width,fun u hu => s.domain u (Icc_subset_Icc_right h hu),
    fun u hu => s.decay u (Icc_subset_Icc_right h hu)⟩

lemma read_neg {u w : ℝ} (hu : u ∈ Ioc (0:ℝ) r) (hw : w ∈ Icc (-ε) ε) :
    (b.read c p u w).1 < 0 := by
  have hh := s.domain _ (Ioc_subset_Icc_self hu) _ hw
  exact plane_sign (c := (b.back (c,ray p u,w)).1) (by rw [hh.back_base.1]; exact s.scale) (hh.back_pos hu.1) _

lemma flight_bounds (hl : 0 < l) (ht : t ∈ Icc l r) (hv : v ∈ Ioc (0:ℝ) ε)
    (hs : ∀ u ∈ Icc l r, 0 < b.heightSpeed c p u) :
    b.amplitude c p l v t ∈ Icc (-ε) ε := by
  have hb := b.amplitude_bounds hv.1 ht.1
    (fun u hu => hs u (Icc_subset_Icc_right ht.2 hu))
    (fun u hu => lt_trans (by norm_num) (s.decay u ⟨hl.le.trans hu.1,hu.2.trans ht.2⟩))
  exact ⟨(neg_nonpos.mpr s.width.le).trans hb.1.le,hb.2.trans hv.2⟩

lemma route_deriv (hl : 0 < l) (ht : t ∈ Icc l r) (hv : v ∈ Ioc (0:ℝ) ε)
    (hs : ∀ u ∈ Icc l r, 0 < b.heightSpeed c p u) :
    0 < b.clock c p l v t ∧ ContinuousAt (b.clock c p l v) t ∧
    HasDerivAt (b.route c p l v)
      (b.clock c p l v t • (p.actual c).field.eval (b.route c p l v t)) t := by
  have ht' := hl.trans_le ht.1
  have hd := b.flight_deriv s.ratio.le hl ht.1 (fun u hu => hs u (Icc_subset_Icc_right ht.2 hu)) v
  have hh : b.Valid (b.flight c p l v t) :=
    s.domain _ ⟨ht'.le,ht.2⟩ _ (s.flight_bounds hl ht hv hs)
  refine ⟨mul_pos (inv_pos.mpr (hs _ ht)) (mul_pos s.scale (hh.back_pos ht')),?_,?_⟩
  · exact ((b.speed_c c s.ratio.le ht').inv₀ (hs _ ht).ne').mul
      (continuousAt_const.mul (hh.reverse.continuousAt.comp hd.continuousAt).snd.fst.snd.fst)
  · have hj := hh.plane_back s.scale ht' s.ratio (ray_physical _ _)
    have he := hj.diff.hasFDerivAt.comp_hasDerivAt t hd
    rw [map_smul,hj.eq,← mul_smul] at he
    exact he

theorem passage (hl : 0 < l) (hlr : l < r) (hv : v ∈ Ioc (0:ℝ) ε)
    (hs : ∀ u ∈ Icc l r, 0 < b.heightSpeed c p u) :
    ∃ T > 0, ∃ γ, Segment (p.actual c).field γ T ∧
      γ 0 = b.read c p l v ∧ γ T = b.read c p r (b.amplitude c p l v r) ∧
      ∀ t ∈ Icc 0 T, (γ t).1 < 0 := by
  obtain ⟨T,hT,γ,hγ,h0,hr,hp⟩ := Saddle.reclock_Icc (X := (p.actual c).field)
    (a := b.clock c p l v) (γ := b.route c p l v) hlr
    (fun _ ht => (s.route_deriv hl ht hv hs).1)
    (fun _ ht => (s.route_deriv hl ht hv hs).2.1.continuousWithinAt)
    (fun _ ht => (s.route_deriv hl ht hv hs).2.2)
  refine ⟨T,hT,γ,hγ,?_,hr,fun t ht => ?_⟩
  · simpa [Chart.route,Chart.flight,Chart.read] using h0
  · obtain ⟨u,hu,he,_⟩ := hp _ ht
    rw [he]
    exact s.read_neg ⟨hl.trans_le hu.1,hu.2⟩ (s.flight_bounds hl hu hv hs)

end Strip
end CrossZero.Horizontal
