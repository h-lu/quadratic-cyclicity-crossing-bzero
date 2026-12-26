module

public import CrossZero.DoubleZero

@[expose] public section

/-! Instantiate the abstract derivative comparison on the entire
local front, including its centre and outer-scale obligations. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
open Center
namespace Sector.Landing
variable (h : g.Landing b U v) (d) (f) (hc : 0 < c) (hU : g.Extent U)

def test (hr : Station w c v (-2) 1) : Test (h.patch d hc hU) f where
  station := hr
  shared := h.shared d hc hU
  admitted := h.admission d f hc hU hr
  form := (h.patch d hc hU).numerator f
  normalize _ _ _ _ := Eventually.of_forall fun _ _ => ⟨1,one_pos,(one_mul _).symm⟩
  outer p hd hk ha hm hg := by
    have hs := (h.patch d hc hU).numerator_c f hr hd hk ha
    have he : (h.patch d hc hU).numerator f (0,p,0) < 0 := by
      rw [Patch.numerator_face _ _ hd hk ha (h.patch d hc hU).zero,
        show (h.patch d hc hU).J (hub 0) = 0 from h.rate0,hm,hg]
      norm_num
    exact (hs.continuousAt.eventually (gt_mem_nhds he)).mono fun _ h _ => h
  shape := h.shape d f hc hU hr

end Sector.Landing

theorem front {M : ℝ} {b : Chart (outer M) (8+1)} (w : Weight b (N+1))
    (hM : 1 ≤ M) (hl : ‖ref 2‖ < M) (hr : ‖ref (-2)‖ < M) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ {κ : ℝ} (g : Sector c κ) (d : g.Timing),
      ∀ᶠ U in 𝓝[>] (0:ℝ), g.Extent U ∧ ∀ᶠ v in 𝓝[>] (0:ℝ),
        ∃ f : Leg w c v 2, ∃ h : g.Landing b U v,
          ∃ hc : 0 < c, ∃ hU : g.Extent U, Nonempty (Test (h.patch d hc hU) f) := by
  filter_upwards [w.valid (Nat.succ_pos _) hM hr,legs w hM hl (by norm_num : (-2:ℝ) < 2),
    Section.at_line_end b hM hr one_pos,self_mem_nhdsWithin] with c hw hf he hc κ g d
  obtain ⟨out,hn,ε,hε,hv⟩ := hw
  filter_upwards [g.extent] with U hU
  refine ⟨hU,?_⟩
  filter_upwards [Bridge.cuts Double.ray hU.reg he,hf,Ioo_mem_nhdsGT hε] with v hg hf hε'
  obtain ⟨f⟩ := hf
  obtain ⟨q⟩ := hg.choose_spec.passage hc
  obtain ⟨h⟩ := Sector.landing hU q
  exact ⟨f,h,hc,hU,⟨h.test d f hc hU ⟨out,hn,ε,Ioo_subset_Ioc_self hε',hv⟩⟩⟩

end CrossZero.UpperArc.Double
