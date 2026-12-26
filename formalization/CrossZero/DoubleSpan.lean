module

public import CrossZero.DoubleThrough

@[expose] public section

/-! On every valid subinterval, a passage at the high end opens
the entire interval. The drift estimate applies at the high end,
and orientation is transported back from the low end. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+2)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
open Center
open Peak (atTime adjustTime)
variable {h : Patch d b v e} {z : Zoom} {A G : ℝ}
variable {ι : Type*} {F : Filter ι} {X : ι → Data} {P : ι → Params} {H U₀ : ι → ℝ}
  {γ : ℝ} {Z : ι → Zoom}
open Peak (family sampled)
variable (s₀ : Escape F P H U₀ 2 1)

variable {σ : Mode}
namespace Test
variable (j : Test h f)
include j s₀

lemma span (hs : σ.valid F P H) :
    ∃ ε > 0, ∀ᶠ i in F, ∀ l r, e-ε < l → r < e+ε → l ≤ r →
      (∀ t ∈ Icc l r, h.live (Escape.coord c H P i t)) →
        Through σ (P i) ((H i)^N) (h.q H P i l) (h.q H P i r) := by
  have hc := f.station.exit.scale
  obtain ⟨a,ha,ha'⟩ := j.transfer s₀ hs
  have ht : Tendsto (fun y : ι × ℝ => Escape.coord c H P y.1 y.2)
      (F ×ˢ 𝓝 e) (𝓝 (Patch.first e)) := ((s₀.chart c).comp tendsto_fst).prodMk_nhds tendsto_snd
  have hu := (Patch.swap_to e).comp ht
  obtain ⟨b,hb,hb'⟩ := window ((hu.eventually (h.nearby f j.station)).and
    ((hu.eventually (h.high hc 4)).and (ht.eventually (h.relative f j.station j.shared j.admitted))))
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [ha',hb',s₀.pos] with i ha' hb' hi l r hl hr hle hv hp
  let p := (physical c (H i) (P i) 0).1
  have he : p.actual c = P i := physical_field hc hi _ _
  have hj : p.flip.flip.actual c = P i := by rw [Settings.flip_flip,he]
  have hs (t) (ht : t ∈ Icc l r) := hb' t (Icc_subset_Ioo
    (lt_of_le_of_lt (sub_le_sub_left (min_le_right a b) e) hl)
    (hr.trans_le (add_le_add_right (min_le_right a b) e)) ht)
  have hm (t) (ht : t ∈ Icc l r) : h.moving f (p.flip,t) := ((hs t ht).1 (hv t ht)).1
  have hg (t) (ht : t ∈ Icc l r) : (p.flip.flip.actual c).regular (h.Q (p.flip,t)) :=
    ((hs t ht).2.1 (hv t ht)).2
  have ho := Moving.interior (w := w) (p := p.flip.flip) (v := v)
    (q := fun t => h.Q (p.flip,t)) (m := fun t => h.M (p.flip,t))
    (y := fun t => h.L f (p.flip,t)) (z := fun t => h.R (p.flip,t))
    (u := fun t => h.rate f (p.flip,t)) (j := fun t => h.J (p.flip,t))
    hm hg (by rw [hj];exact hp)
  rw [hj] at ho
  have hl' := left_mem_Icc.mpr hle
  refine ⟨ho l hl',ho r (right_mem_Icc.mpr hle),?_,ha' l r
    ((sub_le_sub_left (min_le_left a b) e).trans_lt hl)
    (hr.trans_le (add_le_add_right (min_le_left a b) e)) hle hv ho
    (fun t ht => (hm t ht).height)⟩
  have hd := (hs l hl').2.2 (hv l hl')
  change (p.actual c).passes (h.q H P i l) → (p.actual c).f (h.q H P i l) = 0 →
    |(P i).δ| ≤ (c*(H i/c))^N*(p.actual c).phaseDefect at hd
  rw [he,mul_div_cancel₀ _ hc.ne'] at hd
  exact hd hp

end Test
end CrossZero.UpperArc.Double
