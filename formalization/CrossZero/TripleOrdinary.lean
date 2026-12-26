module

public import CrossZero.TripleScale
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! The bounded parts of the high interval are open in the
realization family. We also keep the centred coordinates of its two
possible limiting endpoints. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

open Horizontal Center
variable {k T c : ℝ}

lemma ordinary (ha : Regular k T) (g : k ≤ γ) : BothOrd (bounded a k (-a) γ) T := by
  have hp : BothOrd (bounded a k (-a) k) T := by
    refine ⟨axis_ordinary ha a,?_⟩
    have hh : (bounded a k (-a) k).flip = data (-a) k := rfl
    rw [hh]
    exact axis_ordinary ha _
  rw [ordinary_bounded_iff ha] at hp ⊢
  exact ⟨fun y hy => (hp.1 y hy).trans_le (by gcongr),
    fun y hy => (hp.2 y hy).trans_le (by gcongr)⟩

theorem interior (s : Finite (U : Filter ι) P h u a k T)
    (hr : ∀ᶠ i in (U : Filter ι), Pick K d (P i)) :
    ∀ᶠ i in (U : Filter ι), (P i).openTurn (u i) := by
  have t : ScaleData (U : Filter ι) P h K d a k :=
    ⟨s.field,s.small,s.pos,s.tilt,s.force,hr⟩
  rcases scales t with ⟨γ,hγ,hg⟩|q
  · exact (s.ordinary t.slow_limit hg (ordinary s.regular hγ)).mono fun _ hi => hi.1
  exact (s.large q.small q.positive q.ratio q.slow (by norm_num)).mono fun _ hi => hi.2.1

def normalized (c : ℝ) (h : ι → ℝ) (P : ι → Params) (i : ι) := fullZoom c (h i) (P i) 0
def unpack (c : ℝ) (h : ι → ℝ) (P : ι → Params) := decodeZ c ∘ normalized c h P

lemma normalized_eq (c : ℝ) (h : ι → ℝ) (P : ι → Params) (i : ι) :
    chartZ c (unpack c h P i) = normalized c h P i := chartZ_decode c rfl

namespace ScaleData
variable (s : ScaleData F P h K d a k)
include s

lemma normalized_limit (c : ℝ) (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ)) :
    Tendsto (normalized c h P) F (𝓝 (0,bounded a k (-a) γ,0)) := by
  have hr : Tendsto (fun i => h i/c) F (𝓝 0) := by simpa using s.small.div_const c
  refine hr.prodMk_nhds ((tendsto_const_nhds.prodMk_nhds s.tilt |>.prodMk_nhds
    ((s.force.prodMk_nhds s.slow_limit).prodMk_nhds (hg.prodMk_nhds s.small_δ))).prodMk_nhds ?_)
  simp only [mul_zero]
  exact tendsto_const_nhds

lemma unpack_limit (c : ℝ) (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ)) :
    Tendsto (unpack c h P) F (𝓝 (Center.origin a k 0 (γ-k) 0,0)) := by
  have ht := (decode_limit c a k 0 (-a) γ).comp (s.normalized_limit c hg)
  rw [neg_add_cancel] at ht
  exact ht

lemma represents (hc : 0 < c) : Peak.Represents F P h c (normalized c h P) := by
  filter_upwards [s.positive,Peak.represents (P := P) (h := h) hc s.positive] with i hi hh
  have he : normalized c h P i = Peak.family c h h P i := by
    simp only [normalized,fullZoom,Peak.family,Peak.scaleZ,mul_zero,div_self hi.ne']
  rwa [he]

end ScaleData
end CrossZero.Realization
