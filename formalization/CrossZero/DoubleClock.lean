module

public import CrossZero.DoubleSpan

@[expose] public section

/-! Convert both matched coordinates to one incoming label.
The inverse is exact, including the physical factors c and H. -/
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

def mirror (c : ℝ) (H : ι → ℝ) (P : ι → Params) (i : ι) : Settings :=
  (physical c (H i) (P i) 0).1.flip

lemma mirror_t (c : ℝ) (hs : Escape F P H U₀ 2 1) :
    Tendsto (mirror c H P) F (𝓝 baseP) := by
  have hi := (Settings.flip_c (n := 1)).continuous.tendsto (Equator.ref 2)
  rw [Equator.flip_ref] at hi
  exact hi.comp (hs.chart c)

lemma mirror_pos (hc : 0 < c) (hs : Escape F P H U₀ 2 1) :
    ∀ᶠ i in F, 0 < (mirror c H P i).m := hs.pos.mono fun _ hi => div_pos hi hc

namespace Sector.Timing
variable (d : g.Timing)
def height (H : ι → ℝ) (P : ι → Params) (i : ι) (t : ℝ) :=
  Escape.level H i (d.τ (mirror c H P i,t))

lemma reading (h : Patch d b v e) (hc : 0 < c) (H : ι → ℝ) (P : ι → Params) (i : ι) (t : ℝ) :
    h.q H P i t = d.height H P i (h.tag (mirror c H P i,t)) := by
  change (1/d.τ (mirror c H P i,h.tag (mirror c H P i,t))) / (c*(H i/c))^2 = _
  rw [mul_div_cancel₀ _ hc.ne']
  rfl

lemma fitted (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x in 𝓝 mark, ∀ᶠ y in 𝓝 x, 0 < y.2 →
      0 < g.tag y ∧ g.tag y < A ∧ d.τ (y.1,g.tag y) = y.2 := by
  apply eventually_eventually_nhds.mpr
  filter_upwards [g.gain_c.continuousAt.eventually (lt_mem_nhds g.gain_pos),
    g.tag_c.continuousAt.eventually (gt_mem_nhds (g.tag0.trans_lt hA)),d.recover]
    with y hy hm he hp
  exact ⟨mul_pos hp hy,hm,he⟩

lemma fit (hs : Escape F P H U₀ 2 1) (hA : 0 < A) :
    ∃ S > 0, ∀ t ∈ Ioo (0:ℝ) S, ∃ T > 0, ∀ᶠ i in F,
      let r := g.tag (mirror c H P i,t)
      T < r ∧ r < A ∧ d.height H P i r = Escape.level H i t := by
  have ht : Tendsto (fun t : ℝ => (baseP,t)) (𝓝[>] 0) (𝓝 mark) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  obtain ⟨S,hS,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually
    ((d.fitted _ hA).and (g.tag_c.eventually (by simp))))
  refine ⟨S,hS,fun t ht => ?_⟩
  have hv : Tendsto (fun i => (mirror c H P i,t)) F (𝓝 (baseP,t)) :=
    (mirror_t c hs).prodMk_nhds tendsto_const_nhds
  have hq := ((hh ht).1.self_of_nhds ht.1).1
  refine ⟨_,half_pos hq,?_⟩
  filter_upwards [hv.eventually (hh ht).1,hv.eventually
    ((hh ht).2.continuousAt.eventually (lt_mem_nhds (half_lt_self hq)))] with i hi hp'
  obtain ⟨_,ha,he⟩ := hi ht.1
  exact ⟨hp',ha,congrArg (Escape.level H i) he⟩

lemma endpoint (hs : Escape F P H U₀ 2 1) :
    let T := fun i => g.tag (mirror c H P i,Escape.clock H U₀ i)
    Tendsto T F (𝓝 0) ∧ ∀ᶠ i in F, 0 < T i ∧ d.height H P i (T i) = U₀ i := by
  have ht : Tendsto (fun i => (mirror c H P i,Escape.clock H U₀ i)) F (𝓝 mark) :=
    (mirror_t c hs).prodMk_nhds hs.clock_limit
  constructor
  · simpa only [g.tag0,Function.comp_def] using g.tag_c.continuousAt.tendsto.comp ht
  filter_upwards [ht.eventually (d.fitted 1 one_pos).self_of_nhds,hs.endpoint] with i hi he
  obtain ⟨hp,_,hu⟩ := hi he.1
  exact ⟨hp,(congrArg (Escape.level H i) hu).trans he.2⟩

end Sector.Timing
end CrossZero.UpperArc.Double
