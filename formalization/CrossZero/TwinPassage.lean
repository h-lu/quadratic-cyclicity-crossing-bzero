module

public import CrossZero.TwinInterval

@[expose] public section

/-! Local inward continuation of both real passages. As height
decreases the interval on which the slow speed must be positive
only shortens. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {n N : ℕ} {v c a k T M s t y : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}

lemma Side.inward {f : Side w c v a k T} (h : f.Live (p,y))
    (hs : ∀ u ∈ Icc s y, ∀ᶠ z in 𝓝 (p,u), f.Good z)
    (ht : t ∈ Icc s y) : f.Live (p,t) := by
  have hm : MonotoneOn (fun u => -f.L (p,u)) (Icc s y) := by
    apply closed_monotone
    intro u hu
    have hh := (hs u hu).self_of_nhds
    exact ⟨_,(lastD_eq hh.entry_c).neg,(neg_pos.mpr hh.slope).le⟩
  have hl : f.L (p,y) ≤ f.L (p,t) :=
    neg_le_neg_iff.mp (hm ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2)
  have hp := h.good.valid.ready.ratio
  refine ⟨(hs _ ht).self_of_nhds.domain.mpr ?_, hs _ ht⟩
  exact fun u hu => h.openAt u (Icc_subset_Icc_left (mul_le_mul_of_nonneg_left hl hp.le) hu)

namespace Twin
variable {β γ : ℝ} {x : Data}

def ready (f : Side w c v a k T) (g : Side w c v (-a) k T) (x : Data) :=
  0 < radius x →
    (∀ᶠ z in 𝓝 (zoom (Z x)), f.Good z) ∧ (∀ᶠ z in 𝓝 (swap (zoom (Z x))), g.Good z) ∧
    ((field c (Z x)).passes (heightQ c (Z x)) ↔ Both f g (zoom (Z x)))

lemma ready_near (f : Side w c v a k T) (g : Side w c v (-a) k T) (β γ : ℝ) :
    ∀ᶠ x in 𝓝 (ref a k β γ T), ready f g x := by
  have ht : Tendsto Z (𝓝 (ref a k β γ T)) (𝓝 ((0:ℝ),bounded a k β γ,T)) :=
    (Z_c (s := 1)).continuous.tendsto _
  have hl := limit_zoom (p := bounded a k β γ) rfl ht
  have hr := limit_swap (p := bounded a k β γ) rfl ht
  filter_upwards [hl.eventually f.nearby,hr.eventually g.nearby,hl.eventually (both_near f g)]
    with x hf hg hh hx
  have hp : 0 < (zoom (Z x)).1.m := by
    rw [Z,zoomAt,zoom,Settings.stretch_m,show (setting x).m = 1 from rfl,mul_one];exact hx
  refine ⟨hf hp,hg hp,?_⟩
  rw [← actual_zoom]
  exact (hh hp).1

lemma inward {f : Side w c v a k T} {g : Side w c v (-a) k T}
    (hs : ∀ t ∈ Icc s y, ready f g (level x t)) (hx : 0 < radius x)
    (h : Both f g (zoom (zoomAt x y))) (ht : t ∈ Icc s y) :
    Both f g (zoom (zoomAt x t)) :=
  ⟨Side.inward (p := (setting x).stretch (radius x)) h.1
    (fun u hu => (hs u hu hx).1) ht,
   Side.inward (p := ((setting x).stretch (radius x)).flip) h.2
    (fun u hu => (hs u hu hx).2.1) ht⟩

end Twin
end CrossZero.UpperArc
