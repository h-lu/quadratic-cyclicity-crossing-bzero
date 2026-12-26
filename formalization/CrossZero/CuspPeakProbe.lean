module

public import CrossZero.CuspLogWall

@[expose] public section

/-! The continuous comparison on the finite upper saddle chart. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {K : Set BasePoint} {N J : ℕ} {b : Chart K (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w₀ : Record} {I : Filter Record} {A : Record → Zoom} {M t y : ℝ}

lemma shot_inlet {x : Foot} (h : f.Good x) : Inlet w c v (x.1,f.L x) :=
  ⟨⟨_,h.valid,f.level⟩,h.regular,h.sign,h.range,h.tail_c⟩

lemma shot_speed_c (f : Shot w c v a J) : ContDiffAt ℝ 7 f.speed (ref a,0) :=
  ((Frame.weight_c f.order).1.of_le (by norm_num)).mul f.U_c

lemma shot_top_c (f : Shot w c v a J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → ContinuousAt f.top x := by
  filter_upwards [continuousAt_fst.eventually (f.e.smooth.eventually (by simp))] with x hx hm
  have he : ContinuousAt (fun y : Foot => f.e.E y.1) x :=
    hx.continuousAt.comp (f := Prod.fst) continuousAt_fst
  have hs : ContinuousAt (fun y : Foot => y.2 ^ J) x := by fun_prop
  have ht : ContinuousAt (fun y : Foot => (c*y.1.m)^2) x := by
    unfold Settings.m;fun_prop
  exact (he.sub hs).div ht (pow_pos (mul_pos f.exit.scale hm) 2).ne'

structure PeakCheck (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) : Prop where
  region : Region f g z z.2.2
  probe : Probe w c v f.L g.L f.speed g.speed f.top z
  top : ContinuousAt f.top (zoom z)

lemma peak_check (hd : p.δ = 0) (hk : p.k = -1)
    (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < (zoom z).1.m → 0 < z.2.2 → PeakCheck f g z := by
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,(0:ℝ))
  rw [Shot.zoom0 hd hk] at ht
  filter_upwards [region_near hd hk f g,ht.eventually (shot_top_c f),
    ht.eventually ((shot_speed_c f).eventually (by simp)),
    ((swap_t p.a).comp ht).eventually ((shot_speed_c g).eventually (by simp)),
    ht.eventually (physical_eq f g)] with z hr hc hl hg he hm hy
  have hs := hr hm hy
  have h₁ : f.Good (zoom z) := hs.left
  have h₂ : g.Good (UpperArc.swap (zoom z)) := hs.right
  refine ⟨hs,probe_of_inlets (shot_inlet h₁) (shot_inlet h₂)
    h₁.label_c.continuousAt h₂.label_c.continuousAt hl.continuousAt hg.continuousAt
    h₁.speed_pos h₂.speed_pos ?_ ?_,hc hm⟩
  · have h₀ : (UpperArc.field c z).passes (f.top (zoom z)) ↔
        reaches c (f.physical (zoom z)) ∧ reaches c (g.physical (UpperArc.swap (zoom z))) := by
      rw [← actual_zoom,he]
      exact passes c (f.physical (zoom z))
    exact hs.openAt.symm.trans (h₀.trans (and_congr h₁.domain h₂.domain))
  intro ho
  have hb : Both f g (zoom z) := hs.actual.mp ho.passes
  rw [← actual_zoom]
  exact hb.derivative 1

lemma peak_time_strict (f : Shot w c v a J) (hm : 0 < (zoom z).1.m)
    (ht : 0 < t) (h : t < y) : atQ f z y < atQ f z t :=
  div_lt_div_of_pos_right (sub_lt_sub_left
    (pow_lt_pow_left₀ h ht.le f.power.ne') _) (sq_pos_of_pos (mul_pos f.exit.scale hm))

end CrossZero.Cusp
