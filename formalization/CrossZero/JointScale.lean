module

public import CrossZero.ScaleLimit
public import CrossZero.PhysicalContact

@[expose] public section

/-! An unbounded ratio to the upper scale is possible on a
genuine pair of passages only with a positive dominant B. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {c a k T m β γ : ℝ}

def joint (c L h : ℝ) (p : Params) (u : ℝ) : Zoom :=
  (L/c,((h/L,p.α/h),(p.k/h^2,p.b/L),(p.B/L^2,p.δ)),h^2*u)

def mixedZoom (m a k β γ : ℝ) : Settings := ((m,a),(k,β),(γ,0))

lemma joint_field {L h : ℝ} (hc : 0 < c) (hl : 0 < L) (hh : 0 < h) (p : Params) (u : ℝ) :
    field c (joint c L h p u) = p := by
  simp only [joint,field,Settings.actual,Settings.m,Settings.a,Settings.k,Settings.b,Settings.g,
    Settings.δ,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hh.ne',
    mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne'),mul_div_cancel₀ _ (pow_ne_zero 2 hl.ne')]

lemma joint_height {L h : ℝ} (hc : 0 < c) (hl : 0 < L) (hh : 0 < h) (p : Params) (u : ℝ) :
    heightQ c (joint c L h p u) = u := by
  simp only [heightQ,Q,zoom,joint,Settings.stretch_m,Settings.m,← mul_assoc,
    mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hl.ne',mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

namespace Finite
variable {ι : Type*} {F : Filter ι} {p : ι → Params} {h u L : ι → ℝ}
    (s : Finite F p h u a k T)
include s

lemma restrict {G : Filter ι} (hG : G ≤ F) : Finite G p h u a k T :=
  ⟨s.field.mono_left hG,s.small.mono_left hG,s.pos.filter_mono hG,s.tilt.mono_left hG,
    s.force.mono_left hG,s.height.mono_left hG,s.regular⟩

lemma joint_chart (c : ℝ) (q : Scale.Limit F h (fun i => (p i).b) (fun i => (p i).B) L m β γ) :
    Tendsto (fun i => joint c (L i) (h i) (p i) (u i)) F (𝓝 ((0:ℝ),mixedZoom m a k β γ,T)) := by
  have hd : Tendsto (fun i => (p i).δ) F (𝓝 0) := continuousAt_snd.snd.snd.snd.tendsto.comp s.field
  have hr : Tendsto (fun i => L i/c) F (𝓝 0) := by simpa using q.small.div_const c
  exact hr.prodMk_nhds (((q.main.prodMk_nhds s.tilt).prodMk_nhds
    ((s.force.prodMk_nhds q.first).prodMk_nhds (q.second.prodMk_nhds hd))).prodMk_nhds s.height)

lemma dominant_pos [NeBot F] (q : Scale.Limit F h (fun i => (p i).b) (fun i => (p i).B) L m β γ)
    (hm : m = 0) (hv : ∀ᶠ i in F, (p i).passes (u i)) : 0 < γ := by
  obtain ⟨M,_,B,w,he⟩ := pair a s.regular 0 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,⟨f⟩,⟨r⟩⟩ := hc.exists
  have ht := s.joint_chart c q
  have hz : ∀ᶠ i in F, ValidZ c (joint c (L i) (h i) (p i) (u i)) := by
    filter_upwards [s.pos,q.pos,hv] with i hp hl hh
    refine ⟨div_pos hl f.exit.scale,div_pos hp hl,?_⟩
    rw [joint_field f.exit.scale hl hp,joint_height f.exit.scale hl hp]
    exact hh
  exact (positive_normalization ((limit_polynomials rfl ht f r hz).2.2 hm) (q.zero hm)).1

end Finite
end CrossZero.UpperArc
