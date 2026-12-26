module

public import CrossZero.PeakPattern

@[expose] public section

/-! Inward continuation of both actual open passages. The proof
uses only the initial passage and the monotonicity of each upper
entry label as the turn moves away from the saddle. -/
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

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {u t ε : ℝ}

lemma Shot.good_increase (f : Shot w c v a J) (hut : u ≤ t)
    (hg : ∀ r ∈ Icc u t, f.Good (p,r)) (ho : f.openAt (p,u)) :
    0 < f.tail (p,t) := by
  have hl (r) (hr : r ∈ Icc u t) :
      HasDerivAt (fun y => f.L (p,y)) (f.L (p,r)*f.speed (p,r)*(J:ℝ)/r) r :=
    f.motion (x := (p,r)) (hg r hr).time (hg r hr).entry_c (hg r hr).sign
  have hm : StrictMonoOn (fun r => f.L (p,r)) (Icc u t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => (hl r hr).continuousAt.continuousWithinAt)
    intro r hr
    have h := hg r (interior_subset hr)
    rw [(hl r (interior_subset hr)).deriv]
    exact div_pos (mul_pos (mul_pos h.sign h.speed_pos)
      (by exact_mod_cast f.power : 0 < (J:ℝ))) h.time
  have hy := hg t (right_mem_Icc.mpr hut)
  apply hy.positive.mp
  apply hy.domain.mpr
  have he := hm.monotoneOn (left_mem_Icc.mpr hut) (right_mem_Icc.mpr hut) hut
  exact fun y hh => ho y ⟨(mul_le_mul_of_nonneg_left he hy.valid.ready.ratio.le).trans hh.1,hh.2⟩

structure Region (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (t : ℝ) : Prop where
  left : f.Good (zoom (atTime z t))
  right : g.Good (swap (zoom (atTime z t)))
  actual : (field c z).passes (atQ f z t) ↔ Both f g (zoom (atTime z t))
  openAt : (field c z).passes (atQ f z t) ↔ (field c z).openTurn (atQ f z t)
  tail : (field c z).passes (atQ f z t) ↔
    0 < f.tail (zoom (atTime z t)) ∧ 0 < g.tail (swap (zoom (atTime z t)))
  smooth : SmoothAt f g (atTime z t)

lemma region_near (hd : p.δ = 0) (hk : p.k = -1) (f : Shot w c v p.a J)
    (g : Shot w c v (-p.a) J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < (zoom z).1.m → 0 < z.2.2 → Region f g z z.2.2 := by
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,(0:ℝ))
  rw [Shot.zoom0 hd hk] at ht
  filter_upwards [ht.eventually f.good,ht.eventually ((swap_t p.a).eventually g.good),
    ht.eventually (both_near f g),ht.eventually (open_near f g 0),smooth_at hd hk f g]
    with z hl hr hb ho hs hm ht'
  obtain ⟨hh,hj⟩ := hb hm ht'
  have hq := (ho hm ht').2.2
  rw [actual_zoom] at hh hj hq
  exact ⟨hl hm ht',hr hm ht',hh,hq,hj,hs⟩

lemma Region.bracket (hut : u ≤ t) (h : ∀ r ∈ Icc u t, Region f g z r)
    (ho : (field c z).passes (atQ f z u)) :
    (field c z).openTurn (atQ f z t) := by
  have hb := (h u (left_mem_Icc.mpr hut)).actual.mp ho
  have he := h t (right_mem_Icc.mpr hut)
  apply he.openAt.mp
  exact he.tail.mpr ⟨f.good_increase (p := (zoom z).1) hut
    (fun r hr => (h r hr).left) hb.left.openAt,
    g.good_increase (p := (zoom z).1.flip) hut (fun r hr => (h r hr).right) hb.right.openAt⟩

lemma Ratios.region (s : Ratios F Z ρ p j r) (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    ∀ᶠ y in Inside F, 0 < (zoom (Z y.1)).1.m → Region f g (Z y.1) y.2 := by
  filter_upwards [(sampled_lim s.lim).eventually (region_near s.drift s.force f g),
    inside_time] with y hy ht hm
  have hv := hy hm ht
  exact ⟨hv.left,hv.right,hv.actual,hv.openAt,hv.tail,hv.smooth⟩

end CrossZero.UpperArc.Peak
