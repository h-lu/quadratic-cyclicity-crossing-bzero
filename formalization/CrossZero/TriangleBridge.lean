module

public import CrossZero.TriangleProjection
public import CrossZero.TriangleArc

@[expose] public section

/-! For true invariant lines the transverse foot is exact, at
every sufficiently small fixed section of a regular bridge. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c k l y τ β a : ℝ} {z : Plane} {K : Set BasePoint} {n : ℕ}

namespace Triangle

abbrev Data := ℝ × ℝ × ℝ

def On (c : ℝ) (p : Settings) (x : Data) := Triangle c p x.1 x.2.1 x.2.2

def hit (b : Chart K n) (c : ℝ) (x : Info × ℝ) :=
  ∀ t ∈ Icc 0 x.2, Gate b c (x.1,t)

end Triangle

namespace Bridge
variable {T v s : ℝ} {b : Chart K (n+1)}

def Aligned (g : Passage b c v a k l T) :=
  ∀ᶠ x in 𝓝 (init a k l T,((k,-a,l) : Triangle.Data)),
    Triangle.On c x.1.1 x.2 → barrier x.2.1 x.2.2.2 x.1.2 = 0 → g.L x.1 = x.2.2.2

lemma Cut.aligned (h : Cut b c v a k l T s) (hc : 0 < c)
    (he : ∀ᶠ x in 𝓝 (Triangle.start a k l,(rayPoint k l T s).2), Triangle.hit b c x) :
    ∃ g : Passage b c v a k l T, Aligned g := by
  obtain ⟨g,Z,hZ,hh⟩ := h.refined hc
  let X := (init a k l T,((k,-a,l) : Triangle.Data))
  have ht : Tendsto (fun x : Launch × Triangle.Data => ((x.1.1,x.2),(Z x.1).2)) (𝓝 X)
      (𝓝 (Triangle.start a k l,(rayPoint k l T s).2)) :=
    (continuousAt_fst.fst.prodMk continuousAt_snd).tendsto.prodMk_nhds
      (hZ.comp (continuousAt_fst.tendsto (x := X))).snd_nhds
  refine ⟨g,?_⟩
  filter_upwards [ht.eventually he,continuousAt_fst.eventually hh] with x hx hz ho hb
  obtain ⟨hd,r,w,hw,hw'⟩ := hz
  have hi : barrier x.2.1 x.2.2.2 (Z x.1) = 0 := hw'.symm ▸ on_triangle ho hw hb
  have hp : 0 ≤ (Z x.1).2 := by rw [hw'];exact (sq_nonneg _).trans (hw.mem _ (by simp)).le
  rw [hd,(barrier_zero (show 0 < x.2.2.2 from Triangle.sign ho)).mp hi]
  exact Triangle.exact ho hp hx

theorem aligned (h : Ray a k l) (hp : 0 < 2*l+a) (ht : Regular k T)
    (he : Section.near b c (atLimit a k) (line k l 0)) (hc : 0 < c) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ g : Passage b c v a k l T, Aligned g := by
  have hi : ∀ᶠ x in 𝓝 (Triangle.start a k l,(0:ℝ)), Triangle.hit b c x :=
    near_radial (Triangle.gate h.pos hp he)
  have hh : Tendsto (fun z : Plane => (Triangle.start a k l,z.2))
      (𝓝 (line k l 0)) (𝓝 (Triangle.start a k l,0)) :=
    continuousAt_const.prodMk continuousAt_snd
  have hv := cuts_with (hh.eventually (eventually_eventually_nhds.mpr hi)) h ht he
  filter_upwards [hv] with v h'
  obtain ⟨s,hs,hs'⟩ := h'
  exact hs.aligned hc hs'

end Bridge
end CrossZero.UpperArc
