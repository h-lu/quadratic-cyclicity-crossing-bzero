module

public import CrossZero.DoubleClock
public import CrossZero.DoubleFrontTest

@[expose] public section

/-! Cover precisely the positive part of the front, allowing
the transported weight to vanish on a nontrivial interval. -/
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
namespace Sector.Landing
variable {y z : ℝ}

lemma bracket (ha : a ∈ Ioc (0:ℝ) κ) (hU : 0 < U) (hg : Good c κ p g.B)
    (hy : 0 < y) (h₁ : tag g U (p,-a) ≤ y) (h₂ : y ≤ z) (h₃ : z ≤ tag g U (p,a)) :
    ∃ l r, -a ≤ l ∧ r ≤ a ∧ l ≤ r ∧ tag g U (p,l) = y ∧ tag g U (p,r) = z ∧
      ∀ t ∈ Icc l r, 0 < tag g U (p,t) := by
  have hc : Continuous (fun t => tag g U (p,t)) :=
    (tag_c g U).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (neg_le_self ha.1.le) hc.continuousOn
    (show z ∈ Icc _ _ from ⟨h₁.trans h₂,h₃⟩)
  obtain ⟨l,hl,hf⟩ := intermediate_value_Icc hr.1 hc.continuousOn
    (show y ∈ Icc _ _ from ⟨h₁,h₂.trans he.ge⟩)
  have hs (t) (ht : t ∈ Icc (-a) a) : 1-t ∈ Icc (start κ) (high κ) := by
    unfold start high
    constructor <;> linarith [ht.1,ht.2,ha.1,ha.2]
  have hh := (hg.iff_pos (hs l ⟨hl.1,hl.2.trans hr.2⟩)).mp
    (pos_of_mul_pos_right (show 0 < U * g.B (p,1-l) from hf.trans_gt hy) hU.le)
  refine ⟨l,r,hl.1,hr.2,hl.2,hf,he,fun t ht => mul_pos hU ?_⟩
  exact hg.positive _ (hs _ (Icc_subset_Icc hl.1 hr.2 ht))
    (hh.mono (sub_le_sub_left ht.1 _))

lemma thresholds (hs : Escape F P H U₀ 2 1) (ha : a ∈ Ioc (0:ℝ) κ) (hU : 0 < U) :
    Tendsto (fun i => tag g U (mirror c H P i,-a)) F (𝓝 0) ∧
      ∃ A > 0, ∀ᶠ i in F, A < tag g U (mirror c H P i,a) := by
  have ht (t : ℝ) : Tendsto (fun i => tag g U (mirror c H P i,t)) F (𝓝 (tag g U (baseP,t))) :=
    ((tag_c g U).continuous.tendsto _).comp ((mirror_t c hs).prodMk_nhds tendsto_const_nhds)
  constructor
  · have he : tag g U (baseP,-a) = 0 := by
      rw [tag,g.toFactor.shut (by unfold high;constructor <;> linarith [ha.1,ha.2]),mul_zero]
    exact he ▸ ht (-a)
  have hq : 0 < tag g U (baseP,a) :=
    mul_pos hU (g.toFactor.enter (by unfold start;constructor <;> linarith [ha.1,ha.2]))
  exact ⟨_,half_pos hq,(ht a).eventually (lt_mem_nhds (half_lt_self hq))⟩

variable (j : g.Landing b U v) (d) (hc : 0 < c) (hU : g.Extent U)
include s₀

lemma connect (hj : Test (j.patch d hc hU) f) (hs : σ.valid F P H) :
    ∃ a ∈ Ioc (0:ℝ) U, ∃ S > 0, ∀ t ∈ Ioo 0 S, ∃ T > 0, ∀ᶠ i in F,
      tag g U (mirror c H P i,-a) < T ∧ ∀ y ∈ Ioc 0 T,
        tag g U (mirror c H P i,-a) ≤ y →
        Through σ (P i) ((H i)^N) (d.height H P i y) (Escape.level H i t) := by
  obtain ⟨ε,hε,he⟩ := hj.span s₀ hs
  obtain ⟨a,ha,ha'⟩ := (exists_between (lt_min hε hU.pos))
  have ha₁ := ha'.trans_le (min_le_left ..)
  have ha₂ := (ha'.trans_le (min_le_right ..)).le
  have ha₃ : a ∈ Ioc (0:ℝ) κ := ⟨ha,ha₂.trans hU.small⟩
  obtain ⟨h₀,A,hA,h₁⟩ := thresholds (g := g) s₀ ha₃ hU.pos
  obtain ⟨S,hS,h₂⟩ := d.fit s₀ hA
  refine ⟨a,⟨ha,ha₂⟩,S,hS,fun t ht => ?_⟩
  obtain ⟨T,hT,h₃⟩ := h₂ t ht
  refine ⟨T,hT,?_⟩
  filter_upwards [h₀.eventually (gt_mem_nhds hT),h₁,h₃,he,(mirror_t c s₀).eventually g.good,
    mirror_pos hc s₀] with i hi hu hh hv hg hp
  refine ⟨hi,fun y hy hy' => ?_⟩
  obtain ⟨l,r,hl,hr,hlr,hf,hg',hm⟩ := bracket ha₃ hU.pos hg hy.1 hy' (hy.2.trans hh.1.le)
    (hh.2.1.trans hu).le
  have hq := hv l r (by linarith) (by linarith) hlr (fun s hs => ⟨hp,hm s hs⟩)
  rw [d.reading _ hc,d.reading _ hc] at hq
  change Through σ _ _ (d.height H P i (tag g U (mirror c H P i,l)))
    (d.height H P i (tag g U (mirror c H P i,r))) at hq
  rw [hf,hg',hh.2.2] at hq
  exact hq

end Sector.Landing
end CrossZero.UpperArc.Double
