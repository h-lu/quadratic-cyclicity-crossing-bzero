module

public import CrossZero.PeakDrift
public import CrossZero.PhysicalScale

@[expose] public section

/-! The finite saddle in the original physical parameters, with
neither the relative size of b and B nor the speed of approach restricted. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal
variable {ι : Type*} {F : Filter ι} {p : ι → Params} {h u : ι → ℝ} {a c : ℝ}

structure Limit (F : Filter ι) (p : ι → Params) (h u : ι → ℝ) (a : ℝ) : Prop where
  field : Tendsto p F (𝓝 0)
  small : Tendsto h F (𝓝 0)
  pos : ∀ᶠ i in F, 0 < h i
  tilt : Tendsto (fun i => (p i).α/h i) F (𝓝 a)
  force : Tendsto (fun i => (p i).k/(h i)^2) F (𝓝 (-1))
  height : Tendsto (fun i => (h i)^2*u i) F (𝓝 1)

namespace Limit
variable (s : Limit F p h u a)
include s

lemma chart (c : ℝ) :
    Tendsto (fun i => physical c (h i) (p i) (u i)) F (𝓝 (ref a,1)) := by
  have hB : Tendsto (fun i => (p i).B) F (𝓝 0) := continuousAt_fst.tendsto.comp s.field
  have hb : Tendsto (fun i => (p i).b) F (𝓝 0) := continuousAt_snd.snd.snd.fst.tendsto.comp s.field
  have hd : Tendsto (fun i => (p i).δ) F (𝓝 0) := continuousAt_snd.snd.snd.snd.tendsto.comp s.field
  have hm : Tendsto (fun i => h i/c) F (𝓝 0) := by simpa using s.small.div_const c
  have hg : Tendsto (fun i => (p i).B/c^2) F (𝓝 0) := by simpa using hB.div_const (c^2)
  have hl : Tendsto (fun i => (p i).b/c) F (𝓝 0) := by simpa using hb.div_const c
  exact ((hm.prodMk_nhds s.tilt).prodMk_nhds
    ((s.force.prodMk_nhds hl).prodMk_nhds (hg.prodMk_nhds hd))).prodMk_nhds s.height

theorem drift (N : ℕ) : ∀ᶠ i in F, (p i).root (u i) →
    |(p i).δ| ≤ (h i)^N * (p i).phaseDefect := by
  obtain ⟨c,hc,hc'⟩ := ((drift_scaled a N).and self_mem_nhdsWithin).exists
  have hc'' : 0 < c := hc'
  filter_upwards [(s.chart c).eventually hc,s.pos] with i hi hp
  have hh := hi (div_pos hp hc'')
  rw [physical_field hc'' hp,physical_height hc'' hp] at hh
  simpa only [physical,Settings.m,mul_div_cancel₀ _ hc''.ne'] using hh

variable {M v : ℝ} {J N : ℕ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

def chartCoord (f : Shot w c v a J) (h : ℝ) (p : Params) (u : ℝ) :=
  f.coord (physical c h p u)

lemma coord_limit (f : Shot w c v a J) :
    Tendsto (fun i => chartCoord f (h i) (p i) (u i)) F (𝓝 (ref a,0)) :=
  f.coord_t.comp (s.chart c)

lemma coord_correct (f : Shot w c v a J) :
    ∀ᶠ i in F, (p i).regular (u i) →
      let x := chartCoord f (h i) (p i) (u i)
      0 < x.1.m ∧ 0 < x.2 ∧ x.1.actual c = p i ∧ f.top x = u i := by
  filter_upwards [(s.chart c).eventually f.coord_near,s.pos] with i hi hp hr
  have hm : 0 < (physical c (h i) (p i) (u i)).1.m := div_pos hp f.exit.scale
  have he := physical_field f.exit.scale hp (p i) (u i)
  have hf := physical_height f.exit.scale hp (p i) (u i)
  rw [he,hf] at hi
  obtain ⟨ht,hq⟩ := hi hm hr
  exact ⟨hm,ht,he,by rw [chartCoord,Shot.top,hq,hf]⟩

theorem opens : ∀ᶠ i in F, (p i).regular (u i) →
    ((p i).passes (u i) ↔ (p i).openTurn (u i)) := by
  obtain ⟨M,_,b,w,he⟩ := pair a 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,g,_⟩ := hJ.exists
  filter_upwards [(s.coord_limit f).eventually (open_near f g 0),s.coord_correct f]
    with i hi hp hr
  obtain ⟨hm,ht,he,hq⟩ := hp hr
  have hs := (hi hm ht).2.2
  rwa [he,hq] at hs

end Limit
end CrossZero.UpperArc.Peak
