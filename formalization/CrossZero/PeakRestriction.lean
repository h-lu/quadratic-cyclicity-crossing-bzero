module

public import CrossZero.PeakSelection

@[expose] public section

/-! The two actual open paths in the finite saddle chart impose
the same limiting quadratic restrictions as at interior turns. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {β γ m : ℝ} {U : Ultrafilter ι}


lemma Both.paths (h : Both f g (zoom z)) (hr : 0 < z.1) (hm : 0 < z.2.1.m) :
    b.OpenPath c (z.1,z.2.1,leftY f z) ∧ b.OpenPath c (z.1,z.2.1.flip,rightY g z) := by
  refine ⟨⟨hr,hm,h.left.good.sign,?_⟩,⟨hr,hm,h.right.good.sign,?_⟩⟩
  · rw [largeEntry_eq];exact h.left.openAt
  · rw [largeEntry_eq]
    have hx := h.right.openAt
    rw [← revZ_zoom] at hx
    rw [rightY,← revZ_zoom]
    exact hx

namespace Limit
variable [NeBot F] (s : Limit F P h u a)
include s

lemma dominant_pos (q : Scale.Limit F h (fun i => (P i).b) (fun i => (P i).B) L m β γ)
    (hm : m = 0) (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i)) : 0 < γ := by
  obtain ⟨M,_,b,w,he⟩ := pair a 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hj⟩ := hc.exists
  obtain ⟨v,f,g,_⟩ := hj.exists
  let z (i : ι) := atTime (family c L h P i) (clock f h P u i)
  have hrep : Represents F P h c (family c L h P) := represents f.exit.scale q.pos
  have ht : Tendsto (fun i => zoom (z i)) F (𝓝 (ref a,0)) := by
    apply (s.coord_limit f).congr'
    filter_upwards [hrep] with i hi
    exact Prod.ext hi.2.symm rfl
  have h₁ := f.L_c.continuousAt.tendsto.comp ht
  have h₂ := g.L_c.continuousAt.tendsto.comp ((swap_t a).comp ht)
  have hh : ∀ᶠ i in F, b.OpenPath c ((z i).1,(z i).2.1,leftY f (z i)) ∧
      b.OpenPath c ((z i).1,(z i).2.1.flip,rightY g (z i)) := by
    filter_upwards [ht.eventually (both_near f g),hrep.laws f.exit.scale s.pos,
      s.endpoint f hrep (hu.mono fun _ h => h.1),hu,q.pos,s.pos]
      with i hi ⟨hr,hm',hp,_⟩ ⟨hy,he'⟩ hu' hl hs
    have hv : Both f g (zoom (z i)) := by
      apply (hi hm' hy).1.mp
      rw [actual_zoom,show UpperArc.field c (z i) = P i from hp,
        show f.top (zoom (z i)) = u i from he']
      exact hu'.2
    exact hv.paths hr (div_pos hs hl)
  have h₃ := s.scale_limit c q.small q.main q.first q.second
  have hr := Chart.large_restrict (b := b) (d := b) (c := c) h₃.fst_nhds
    h₃.snd_nhds.fst_nhds h₁ h₂ (hh.mono fun _ hi => hi.1) (hh.mono fun _ hi => hi.2) hm
  exact (positive_normalization (p := mixedZoom m a (-1) β γ) hr (q.zero hm)).1

end Limit
end CrossZero.UpperArc.Peak
