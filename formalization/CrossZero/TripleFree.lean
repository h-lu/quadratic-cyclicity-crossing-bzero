module

public import CrossZero.TripleEndpoint

@[expose] public section

/-! An endpoint can lie on a zero of the limiting quadratic.
If the zero is crossed with positive slope, positivity of the
actual scaled speed there controls the entire outward ray. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
open Saddle
variable {n N : ℕ} {M c v y r : ℝ} {p : Settings}
    {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}

def Free (b : Chart (outer M) (n+1)) (c : ℝ) (p : Settings) (l : ℝ) :=
  ∀ x ∈ Icc l 1, 0 < x → 0 < b.heightSpeed c p x

lemma Free.allowed {l u : ℝ} (h : Free b c p l) (hu : 0 < u) (hl : l ≤ u) :
    Horizontal.allowed b c p u 1 :=
  fun x hx => h x ⟨hl.trans hx.1,hx.2⟩ (hu.trans_le hx.1)

namespace Chart

def sectionSpeed (b : Chart (outer M) (n+1)) (c : ℝ) (z : (ℝ × Settings) × ℝ) :=
  b.scaled c (z.1.1,z.1.2,z.2)

lemma section_rising (b : Chart (outer M) (n+1)) (c : ℝ)
    (hm : p.m = 1) (hy : 0 ≤ y) (ht : 0 < 2*y - p.b) :
    ∃ t > y, ∀ᶠ z : Zoom in 𝓝 (0,p,y), ∀ u ∈ Icc z.2.2 t,
      b.scaled c z ≤ b.scaled c (z.1,z.2.1,u) := by
  have h : ContDiffAt ℝ (1+1:ℕ) (b.sectionSpeed c) ((0,p),y) :=
    ((b.scaled_c c hy 0 p).of_le (by exact_mod_cast (show 1+1 ≤ n+1+3 by omega))).comp _
      (f := fun z : (ℝ × Settings) × ℝ => (z.1.1,z.1.2,z.2)) (by fun_prop)
  have hd : 0 < lastD (b.sectionSpeed c) ((0,p),y) := by
    have he := (((hasDerivAt_id' y).pow 2).sub ((hasDerivAt_id' y).const_mul p.b)).add_const p.g
    have hd : HasDerivAt (fun t => t^2-p.b*t+p.g) (2*y-p.b) y := by
      simpa [Pi.pow_apply,Pi.sub_apply] using he
    simpa [lastD,sectionSpeed,leading,hm,hd.deriv] using ht
  obtain ⟨s,hs,l,hl,hsub⟩ := mem_nhds_prod_iff.mp
    ((h.eventually (by simp)).and ((lastD_smooth h).continuousAt.eventually (lt_mem_nhds hd)))
  obtain ⟨u,v,hv,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hl
  obtain ⟨t,ht,ht'⟩ := exists_between hv.2
  have hf : ContinuousAt (fun z : Zoom => (z.1,z.2.1)) (0,p,y) := by fun_prop
  refine ⟨t,ht,?_⟩
  filter_upwards [hf.eventually (eventually_mem_set.mpr hs),
    continuousAt_snd.snd.eventually (Ioo_mem_nhds hv.1 ht)] with z hz hz' a ha
  have h₁ : ∀ x ∈ Ioo u v, ContDiffAt ℝ (1+1:ℕ) (b.sectionSpeed c) ((z.1,z.2.1),x) ∧
      0 < lastD (b.sectionSpeed c) ((z.1,z.2.1),x) :=
    fun x hx => hsub (show ((z.1,z.2.1),x) ∈ s ×ˢ l from ⟨hz,hi hx⟩)
  have h₂ : StrictMonoOn (fun x => b.sectionSpeed c ((z.1,z.2.1),x)) (Ioo u v) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun x hx => (lastD_eq (h₁ x hx).1).continuousAt.continuousWithinAt
    exact fun x hx => (h₁ x (interior_subset hx)).2
  exact h₂.monotoneOn ⟨hz'.1,hz'.2.trans ht'⟩ ⟨hz'.1.trans_le ha.1,ha.2.trans_lt ht'⟩ ha.1

lemma scaled_free (b : Chart (outer M) (n+1)) (hc : 0 < c)
    (hM : 1 ≤ M) (h0 : ‖atLimit p.a p.k‖ < M) (hd : p.δ = 0)
    (hm : p.m = 1) (hy : 0 ≤ y) (ht : 0 < 2*y - p.b) (hq : 0 ≤ quadratic p y) :
    ∀ᶠ z : Zoom in 𝓝 (0,p,y), 0 < z.1 → z.2.1.m = 1 → 0 ≤ z.2.2 →
      0 < b.scaled c z → Free b c (zoom z).1 ((zoom z).1.m*z.2.2) := by
  obtain ⟨t,hyt,hh⟩ := b.section_rising c hm hy ht
  have ho : Ordinary p t := by
    rw [ordinary_iff]
    refine ⟨hy.trans_lt hyt,fun u hu => ?_⟩
    have hu' := hyt.trans_le hu
    have hs := mul_pos (sub_pos.mpr hu') (show 0 < u+y-p.b by linarith)
    unfold quadratic at *
    linarith
  obtain ⟨_,_,hf⟩ := b.finite_near hc hM h0 hd ho
  have hlim : Tendsto (fun z : Zoom => (z.1,z.2.1,t)) (𝓝 (0,p,y)) (𝓝 (0,p,t)) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.fst.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hh,hlim.eventually hf] with z h₁ h₂ hr hq' hy' hp
  rcases z with ⟨r,q,v⟩
  change q.m = 1 at hq'
  have he : (q.stretch r).m = r := by simp [hq']
  change Free b c (q.stretch r) ((q.stretch r).m*v)
  rw [he]
  intro x hx hx'
  rcases le_total (r*t) x with ha|ha
  · exact (h₂ hr hq').2.1 _ ⟨ha,hx.2⟩
  change 0 < r at hr
  have hu := h₁ (x/r) ⟨(le_div_iff₀' hr).mpr hx.1,(div_le_iff₀' hr).mpr ha⟩
  have hh' := b.speed_scale c r q (div_pos hx' hr).le
  have hl := hh'.trans_gt (mul_pos (sq_pos_of_pos (mul_pos hc hr)) (hp.trans_le hu))
  simp only [speedIn,zoom,foot_eq (show 0 < (q.stretch r).m by rwa [he]),
    he,mul_div_cancel₀ x hr.ne'] at hl
  exact mul_pos hx' hl

end Chart

lemma Weight.free_near (w : Weight b (N+1)) (hM : 1 ≤ M)
    (h0 : ‖atLimit p.a p.k‖ < M) (hd : p.δ = 0)
    (hm : p.m = 1) (hy : 0 ≤ y) (ht : 0 < 2*y - p.b) (hq : 0 ≤ quadratic p y)
    (e : Exit b c (atLimit p.a p.k)) (h : 0 < w.normValue c (atLimit p.a p.k)) (hv : 0 < v) :
    ∀ᶠ z : Zoom in 𝓝 (0,p,y), 0 < z.1 → z.2.1.m = 1 → 0 ≤ z.2.2 →
      0 < w.reduced c (fixedV v) z → Free b c (zoom z).1 ((zoom z).1.m*z.2.2) := by
  have hlim : Tendsto zoom (𝓝 (0,p,y)) (𝓝 (atLimit p.a p.k,y)) := by
    rw [← zoom_zero hd]
    exact (zoom_c (s := 1)).continuous.continuousAt
  filter_upwards [b.scaled_free e.scale hM h0 hd hm hy ht hq,
    hlim.eventually (w.denominator_near (Nat.succ_pos _) e h hy
      (V := fixedV v) hv contDiffAt_const)] with z hf hz hr hm' hy' hp
  exact hf hr hm' hy' ((div_pos_iff_of_pos_right hz.2.1).mp hp)

lemma Chart.large_free (b : Chart (outer M) (n+1)) (hc : 0 < c)
    (hM : 1 ≤ M) (h0 : ‖atLimit p.a p.k‖ < M) (hd : p.δ = 0) (hm : p.m = 0)
    (hb : |p.b| < 2) :
    ∀ᶠ z : Zoom in 𝓝 (0,p,0), 0 < z.1 → 0 < z.2.1.m → z.2.1.g = 1 →
      Free b c (zoom z).1 0 := by
  obtain ⟨_,_,h⟩ := b.large_near hc hM h0 hd hm hb 0
  let f (x : (ℝ × Settings) × ℝ) : Zoom := (x.1.1,x.1.2,x.2)
  have ht : Tendsto f (𝓝 ((0,p),0)) (𝓝 (0,p,0)) := by
    change ContinuousAt f _
    unfold f
    fun_prop
  obtain ⟨s,hs,t,ht,hsub⟩ := mem_nhds_prod_iff.mp (ht.eventually h)
  have hf : ContinuousAt (fun z : Zoom => (z.1,z.2.1)) (0,p,0) := by fun_prop
  filter_upwards [hf.eventually (eventually_mem_set.mpr hs)] with z hz hr hq hg x hx hx'
  have he : Tendsto (fun u => largeEntry (z.1,z.2.1,u)) (𝓝[>] 0) (𝓝 0) := by
    simpa [largeEntry] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).const_mul z.2.1.m |>.const_mul z.1))
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have hq' : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ t := mem_nhdsWithin_of_mem_nhds ht
  obtain ⟨u,hu,hv,hw⟩ := (hp.and (hq'.and (he.eventually (gt_mem_nhds hx')))).exists
  have ha := hsub (show ((z.1,z.2.1),u) ∈ s ×ˢ t from ⟨hz,hv⟩)
  exact (ha ⟨hr,hq,hu,hg⟩).2.1 x ⟨hw.le,hx.2⟩

end CrossZero.Horizontal
