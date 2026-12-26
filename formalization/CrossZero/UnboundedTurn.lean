module

public import CrossZero.PhysicalScale
public import CrossZero.PeakScale

@[expose] public section

/-! Common scaling of a turn with h²Q tending to positive infinity.
The field is held fixed between the cut and the given turn. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}

structure Escape (F : Filter ι) (P : ι → Params) (h u : ι → ℝ) (a k : ℝ) : Prop where
  field : Tendsto P F (𝓝 0)
  small : Tendsto h F (𝓝 0)
  pos : ∀ᶠ i in F, 0 < h i
  tilt : Tendsto (fun i => (P i).α/h i) F (𝓝 a)
  force : Tendsto (fun i => (P i).k/(h i)^2) F (𝓝 k)
  height : Tendsto (fun i => (h i)^2*u i) F atTop

namespace Escape

def clock (h u : ι → ℝ) (i : ι) := 1/((h i)^2*u i)
def level (h : ι → ℝ) (i : ι) (t : ℝ) := (1/t)/(h i)^2
def cut (h : ι → ℝ) (t : ℝ) (i : ι) := level h i t

variable (s : Escape F P h u a k)
include s

lemma endpoint : ∀ᶠ i in F, 0 < clock h u i ∧ level h i (clock h u i) = u i := by
  filter_upwards [s.pos,s.height.eventually (eventually_gt_atTop 0)] with i hp hu
  exact ⟨one_div_pos.mpr hu,by rw [level,clock,one_div_one_div,mul_div_cancel_left₀ _ (pow_pos hp 2).ne']⟩

lemma clock_limit : Tendsto (clock h u) F (𝓝 0) := by
  unfold clock
  simp only [one_div]
  exact s.height.inv_tendsto_atTop

lemma chart (c : ℝ) : Tendsto (fun i => (physical c (h i) (P i) 0).1) F (𝓝 (atLimit a k)) := by
  have hB : Tendsto (fun i => (P i).B) F (𝓝 0) := s.field.fst_nhds
  have hb : Tendsto (fun i => (P i).b) F (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hd : Tendsto (fun i => (P i).δ) F (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have hm : Tendsto (fun i => h i/c) F (𝓝 0) := by simpa using s.small.div_const c
  have hg : Tendsto (fun i => (P i).B/c^2) F (𝓝 0) := by simpa using hB.div_const (c^2)
  have hl : Tendsto (fun i => (P i).b/c) F (𝓝 0) := by simpa using hb.div_const c
  exact (hm.prodMk_nhds s.tilt).prodMk_nhds
    ((s.force.prodMk_nhds hl).prodMk_nhds (hg.prodMk_nhds hd))

lemma finite_cut {t : ℝ} (ht : Regular k (1/t)) : Finite F P h (cut h t) a k (1/t) := by
  refine ⟨s.field,s.small,s.pos,s.tilt,s.force,tendsto_const_nhds.congr' ?_,ht⟩
  filter_upwards [s.pos] with i hi
  exact (mul_div_cancel₀ _ (pow_pos hi 2).ne').symm

lemma scale_limit (c : ℝ) (hL : Tendsto L F (𝓝 0))
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(L i)^2) F (𝓝 γ)) :
    Tendsto (Peak.family c L h P) F (𝓝 ((0:ℝ),((m,a),(k,β),(γ,0)),0)) := by
  have hd : Tendsto (fun i => (P i).δ) F (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have hr : Tendsto (fun i => L i/c) F (𝓝 0) := by simpa using hL.div_const c
  exact hr.prodMk_nhds (((hm.prodMk_nhds s.tilt).prodMk_nhds ((s.force.prodMk_nhds hb).prodMk_nhds
    (hg.prodMk_nhds hd))).prodMk_nhds tendsto_const_nhds)

end Escape
end CrossZero.UpperArc
