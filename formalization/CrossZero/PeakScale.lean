module

public import CrossZero.PeakComparable

@[expose] public section

/-! A common physical normalization for both lower scales.
The measured drift is little-o of every controlling asymmetry. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {β B m γ : ℝ}

lemma relative_drift (hp : Tendsto P F (𝓝 0)) (hρ : ∀ᶠ i in F, 0 < ρ i)
    (ha : Tendsto (fun i => (P i).α/ρ i) F (𝓝 0))
    (hb : Tendsto (fun i => (P i).b/ρ i) F (𝓝 0))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect) :
    Tendsto (fun i => (P i).δ/ρ i) F (𝓝 0) := by
  have hk : Tendsto (fun i => (P i).k) F (𝓝 0) := hp.snd_nhds.fst_nhds
  have hB : Tendsto (fun i => (P i).B) F (𝓝 0) := hp.fst_nhds
  have hq : ContinuousAt q₀ 0 := by unfold q₀;fun_prop (disch := norm_num)
  have hv := (hb.add (ha.mul (hq.tendsto.comp hk))).abs.add
    (ha.abs.mul (hB.sub (continuousAt_Bstar_zero.tendsto.comp hk)).abs)
  simp only [zero_mul,add_zero,abs_zero,Function.comp_def] at hv
  apply squeeze_zero_norm' _ hv
  filter_upwards [hρ,hd] with i hi hh
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hi]
  apply (div_le_div_of_nonneg_right hh hi.le).trans
  rw [Params.phaseDefect,div_mul_eq_mul_div,← add_div,abs_div,abs_div,abs_of_pos hi]
  exact le_of_eq (by ring)

def scaleZ (c L h : ℝ) (p : Params) : Zoom :=
  (L/c,((h/L,p.α/h),(p.k/h^2,p.b/L),(p.B/L^2,p.δ)),0)

def family (c : ℝ) (L h : ι → ℝ) (P : ι → Params) (i : ι) := scaleZ c (L i) (h i) (P i)

lemma represents (hc : 0 < c) (hL : ∀ᶠ i in F, 0 < L i) :
    Represents F P h c (family c L h P) := by
  filter_upwards [hL] with i hi
  refine ⟨div_pos hi hc,?_⟩
  simp only [family,scaleZ,zoom,Settings.stretch,physical,Settings.m,Settings.a,Settings.k,
    Settings.b,Settings.g,Settings.δ,Prod.mk.injEq]
  field_simp
  simp

namespace Limit
variable (s : Limit F P h u a)
include s

lemma scale_limit (c : ℝ) (hL : Tendsto L F (𝓝 0))
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ)) :
    Tendsto (family c L h P) F (𝓝 ((0:ℝ),((m,a),(-1,β),(γ,0)),0)) := by
  have hd : Tendsto (fun i => (P i).δ) F (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have hr : Tendsto (fun i => L i/c) F (𝓝 0) := by simpa using hL.div_const c
  exact hr.prodMk_nhds (((hm.prodMk_nhds s.tilt).prodMk_nhds ((s.force.prodMk_nhds hb).prodMk_nhds
    (hg.prodMk_nhds hd))).prodMk_nhds tendsto_const_nhds)

lemma drift_ratio (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hρ : ∀ᶠ i in F, 0 < ρ i)
    (ha : Tendsto (fun i => (P i).α/h i/ρ i) F (𝓝 j))
    (hb : Tendsto (fun i => (P i).b/L i/ρ i) F (𝓝 B))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect) :
    Tendsto (fun i => (P i).δ/ρ i) F (𝓝 0) := by
  apply relative_drift s.field hρ _ _ hd
  · have hh := s.small.mul ha
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [s.pos] with i hi
    rw [← mul_div_assoc,mul_div_cancel₀ _ hi.ne']
  have hh := hL.mul hb
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [hl] with i hi
  rw [← mul_div_assoc,mul_div_cancel₀ _ hi.ne']

end Limit
end CrossZero.UpperArc.Peak
