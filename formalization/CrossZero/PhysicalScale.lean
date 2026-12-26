module

public import CrossZero.FiniteDrift

@[expose] public section

/-! Convert the finite-turn statements to the original parameters.
The scale h can be chosen separately at each observation. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal

def physical (c h : ℝ) (p : Params) (u : ℝ) : Family :=
  (((h/c,p.α/h),(p.k/h^2,p.b/c),(p.B/c^2,p.δ)),h^2*u)

variable {ι : Type*} {F : Filter ι} {p : ι → Params} {h u : ι → ℝ} {a k T c : ℝ}

lemma physical_field {h : ℝ} (hc : 0 < c) (hh : 0 < h) (p : Params) (u : ℝ) :
    (physical c h p u).1.actual c = p := by
  simp [physical,Settings.actual,Settings.m,Settings.a,Settings.k,Settings.g,Settings.b,Settings.δ,
    mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne'),
    mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne'),Params.α,Params.k,Params.δ,Params.b,Params.B]

lemma physical_height {h : ℝ} (hc : 0 < c) (hh : 0 < h) (p : Params) (u : ℝ) :
    Q c (physical c h p u) = u := by
  simp only [Q,physical,Settings.m,mul_div_cancel₀ _ hc.ne',mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

structure Finite (F : Filter ι) (p : ι → Params) (h u : ι → ℝ) (a k T : ℝ) : Prop where
  field : Tendsto p F (𝓝 0)
  small : Tendsto h F (𝓝 0)
  pos : ∀ᶠ i in F, 0 < h i
  tilt : Tendsto (fun i => (p i).α/h i) F (𝓝 a)
  force : Tendsto (fun i => (p i).k/(h i)^2) F (𝓝 k)
  height : Tendsto (fun i => (h i)^2*u i) F (𝓝 T)
  regular : Regular k T

namespace Finite
variable (s : Finite F p h u a k T)
include s

lemma chart (c : ℝ) :
    Tendsto (fun i => physical c (h i) (p i) (u i)) F (𝓝 (atLimit a k,T)) := by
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
  obtain ⟨c,hc,hc'⟩ := ((finite_drift_scaled a s.regular N).and self_mem_nhdsWithin).exists
  have hc'' : 0 < c := hc'
  filter_upwards [(s.chart c).eventually hc,s.pos] with i hi hp
  have hh := hi (div_pos hp hc'')
  rw [physical_field hc'' hp,physical_height hc'' hp] at hh
  simpa only [physical,Settings.m,mul_div_cancel₀ _ hc''.ne'] using hh

theorem opens : ∀ᶠ i in F, (p i).regular (u i) ∧
    ((p i).passes (u i) ↔ (p i).openTurn (u i)) := by
  obtain ⟨M,_,b,w,he⟩ := pair a s.regular 0 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,⟨f⟩,⟨g⟩⟩ := hc.exists
  have ht := s.chart c
  filter_upwards [ht.eventually (open_near f g 0),ht.eventually
    (regular_near f.exit.scale a s.regular 0),s.pos] with i ho hr hp
  have hm : 0 < (physical c (h i) (p i) (u i)).1.m := div_pos hp f.exit.scale
  rw [← physical_height f.exit.scale hp (p i) (u i)]
  exact (physical_field f.exit.scale hp (p i) (u i)) ▸ And.intro (hr hm).2 (ho hm).2.2

end Finite
end CrossZero.UpperArc
