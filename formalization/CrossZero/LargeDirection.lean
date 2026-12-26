module

public import CrossZero.LargeField

@[expose] public section

/-! Large ordinary orientation in the original parameters, at
the original height Q and for the actual derivative of D. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {c h L a k T β : ℝ} {p : Params}

namespace Far
def coords (c L h : ℝ) (p : Params) (u : ℝ) : Data :=
  (((((L/c,h/L),(p.k/h^2,h^2*u)),p.α/h),p.b/L),p.δ)

lemma coords_field (hc : 0 < c) (hl : 0 < L) (hh : 0 < h) (hp : p.B = L^2) (u : ℝ) :
    read c (coords c L h p u) = p := by
  simp only [read,coords,field,unpack,Settings.actual,Settings.m,Settings.a,Settings.k,Settings.b,
    Settings.g,Settings.δ,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hl.ne',
    mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne'),mul_one,← hp]

lemma coords_height (hc : 0 < c) (hl : 0 < L) (hh : 0 < h) (p : Params) (u : ℝ) :
    heightQ c (unpack (coords c L h p u)) = u := by
  simp only [heightQ,Q,unpack,coords,zoom,Settings.stretch_m,Settings.m,← mul_assoc,
    mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hl.ne',mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

end Far

namespace Finite
variable {ι : Type*} {F : Filter ι} {p : ι → Params} {h u L : ι → ℝ}
  (s : Finite F p h u a k T)
include s

lemma large_chart (c : ℝ) (hL : Tendsto L F (𝓝 0))
    (hm : Tendsto (fun i => h i/L i) F (𝓝 0))
    (hb : Tendsto (fun i => (p i).b/L i) F (𝓝 β)) :
    Tendsto (fun i => Far.coords c (L i) (h i) (p i) (u i)) F (𝓝 (Far.ref a k β T)) := by
  have hd : Tendsto (fun i => (p i).δ) F (𝓝 0) := continuousAt_snd.snd.snd.snd.tendsto.comp s.field
  have hr : Tendsto (fun i => L i/c) F (𝓝 0) := by simpa using hL.div_const c
  exact ((((hr.prodMk_nhds hm).prodMk_nhds
    (s.force.prodMk_nhds s.height)).prodMk_nhds s.tilt).prodMk_nhds hb).prodMk_nhds hd

theorem large (hL : Tendsto L F (𝓝 0)) (hB : ∀ᶠ i in F, 0 < L i ∧ (p i).B = (L i)^2)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 0)) (hb : Tendsto (fun i => (p i).b/L i) F (𝓝 β))
    (ho : |β| < 2) :
    ∀ᶠ i in F, Bstar (p i).k < (p i).B ∧ (p i).openTurn (u i) ∧
      (0 < (p i).phaseDefect → |(p i).δ| ≤ (p i).phaseDefect →
       (p i).D 1 (u i) = 0 → (p i).directed (u i)) := by
  obtain ⟨M,hM,B,w,he⟩ := pair a s.regular 2 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,⟨f⟩,⟨g⟩⟩ := hc.exists
  have ht := s.large_chart c hL hm hb
  filter_upwards [ht.eventually (Far.near ho hM f g),hB,s.pos] with i hi h hp
  have hz := hi ⟨div_pos h.1 f.exit.scale,div_pos hp h.1⟩
  simpa only [Far.coords_field f.exit.scale h.1 hp h.2,Far.coords_height f.exit.scale h.1 hp] using hz

theorem large_sign (hL : Tendsto L F (𝓝 0)) (hB : ∀ᶠ i in F, 0 < L i ∧ (p i).B = (L i)^2)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 0)) (hb : Tendsto (fun i => (p i).b/L i) F (𝓝 β))
    (ho : |β| < 2) :
    ∀ᶠ i in F, Bstar (p i).k < (p i).B ∧ (p i).openTurn (u i) ∧
      (0 ≤ (p i).α → 0 < (p i).phaseDefect → |(p i).δ| ≤ (p i).phaseDefect →
       (p i).D 1 (u i) = 0 → 0 < (p i).α ∧ deriv ((p i).D 1) (u i) < 0) := by
  filter_upwards [s.large hL hB hm hb ho] with i hi
  refine ⟨hi.1,hi.2.1,fun ha hp hd hz => ?_⟩
  obtain ⟨h₁,_,h₂⟩ := (hi.2.2 hp hd hz).sign ha
  exact ⟨h₁,neg_of_mul_neg_right h₂ (sub_pos.mpr hi.1).le⟩

end Finite
end CrossZero.UpperArc
