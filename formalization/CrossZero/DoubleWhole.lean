module

public import CrossZero.AfterCover

@[expose] public section

/-! The two double-root charts meet at exactly the same physical
turn. Their union covers every escaping upper endpoint and
connects it to all sufficiently small fixed reciprocal cuts. -/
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
include s₀

lemma joined (d : g.Timing) (hc : 0 < c) (hU : g.Extent U) (h₂ : g.Extent (2*U))
    (hw : After.Supply w c) (j : g.Landing b U v) (hj : Test (j.patch d hc hU) f)
    (hs : σ.valid F P H) :
    ∃ S > 0, ∀ t ∈ Ioo 0 S, ∀ᶠ i in F,
      Through σ (P i) ((H i)^N) (U₀ i) (Escape.cut H t i) := by
  obtain ⟨a,ha,S,hS,hf⟩ := j.connect d s₀ hc hU hj hs
  have hh := After.cover d s₀ hc hw hs ha h₂
  obtain ⟨ht,he⟩ := d.endpoint s₀
  refine ⟨S,hS,fun t ht' => ?_⟩
  obtain ⟨T,hT,hi⟩ := hf t ht'
  filter_upwards [hh,he,ht.eventually (gt_mem_nhds hT),hi] with i hv hu hz hw
  let r := g.tag (mirror c H P i,Escape.clock H U₀ i)
  let D := Sector.Landing.tag g U (mirror c H P i,-a)
  rw [← hu.2]
  rcases le_total D r with hl|hl
  · exact hw.2 r ⟨hu.1,hz.le⟩ hl
  exact (hv r hu.1 hl).trans (hw.2 D ⟨hu.1.trans_le hl,hw.1.le⟩ le_rfl)

theorem whole (hs : σ.valid F P H) (N : ℕ) :
    ∃ S > 0, ∀ t ∈ Ioo 0 S, ∀ᶠ i in F,
      Through σ (P i) ((H i)^N) (U₀ i) (Escape.cut H t i) := by
  let R := max ‖ref 2‖ ‖ref (-2)‖ + 1
  have h₁ : ‖ref 2‖ < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : ‖ref (-2)‖ < R := (le_max_right _ _).trans_lt (lt_add_one _)
  have hR : 1 ≤ R := by
    unfold R
    linarith [norm_nonneg (ref 2),le_max_left ‖ref 2‖ ‖ref (-2)‖]
  have hk : IsCompact (outer R) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (8+1)
  obtain ⟨w⟩ := Horizontal.weight b hk (N+2)
  obtain ⟨c,hf,hw,hc⟩ := ((front w hR h₁ h₂).and
    ((After.supply w hR h₁ h₂).and self_mem_nhdsWithin)).exists
  obtain ⟨κ,⟨g⟩⟩ := sector hc
  obtain ⟨d⟩ := g.timing
  have hT : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,(eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t ht => (show 0 < 2*t from mul_pos zero_lt_two (show 0 < t from ht))⟩
    simpa only [mul_zero,id_eq] using
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul 2)
  obtain ⟨U,⟨hU,hv⟩,he⟩ := ((hf g d).and (hT.eventually g.extent)).exists
  obtain ⟨v,f,j,hc,hU,⟨hj⟩⟩ := hv.exists
  exact joined s₀ d hc hU he hw j hj hs

end CrossZero.UpperArc.Double
