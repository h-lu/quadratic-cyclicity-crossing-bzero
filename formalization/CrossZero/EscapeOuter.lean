module

public import CrossZero.EquatorRaySlope
public import CrossZero.LargeDirection
public import CrossZero.PeakSelection

@[expose] public section

/-! The scale sqrt(B), a signed relative drift estimate and the
true physical field and time at the endpoint. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
variable {ρ : ι → ℝ} {j r : ℝ}

open Peak (atTime family untwist tiltOf)
open Equator (ray)

structure FarScale (F : Filter ι) (P : ι → Params) (h L : ι → ℝ) (β : ℝ) : Prop where
  small : Tendsto L F (𝓝 0)
  positive : ∀ᶠ i in F, 0 < L i ∧ (P i).B = L i^2
  ratio : Tendsto (fun i => h i/L i) F (𝓝 0)
  slow : Tendsto (fun i => (P i).b/L i) F (𝓝 β)

lemma FarScale.pos (q : FarScale F P h L β) : ∀ᶠ i in F, 0 < L i :=
  q.positive.mono fun _ hi => hi.1

lemma FarScale.unit (q : FarScale F P h L β) : ∀ᶠ i in F, (P i).B/L i^2 = 1 :=
  q.positive.mono fun _ hi => by rw [hi.2,div_self (pow_pos hi.1 2).ne']

lemma signed_drift (hp : Tendsto P F (𝓝 0))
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
  filter_upwards [hd] with i hh
  rw [Real.norm_eq_abs,abs_div]
  apply (div_le_div_of_nonneg_right hh (abs_nonneg _)).trans
  rw [Params.phaseDefect,div_mul_eq_mul_div,← add_div,abs_div,abs_div]
  exact le_of_eq (by ring)


namespace Escape

def endZ (c : ℝ) (L h : ι → ℝ) (P : ι → Params) (u : ι → ℝ) (i : ι) :=
  atTime (family c L h P i) (clock h u i)

variable (s : Escape F P h u a k)
include s

lemma drift_ratio (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (ha : Tendsto (fun i => (P i).α/h i/ρ i) F (𝓝 j))
    (hb : Tendsto (fun i => (P i).b/L i/ρ i) F (𝓝 r))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect) :
    Tendsto (fun i => (P i).δ/ρ i) F (𝓝 0) := by
  apply signed_drift s.field _ _ hd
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


lemma end_lim (c : ℝ) (q : FarScale F P h L β) :
    Tendsto (endZ c L h P u) F (𝓝 ((0:ℝ),((0,a),(k,β),(1,0)),0)) := by
  have ht := s.scale_limit c q.small q.ratio q.slow
    (tendsto_const_nhds.congr' (q.unit.mono fun _ hi => hi.symm))
  exact ht.fst_nhds.prodMk_nhds (ht.snd_nhds.fst_nhds.prodMk_nhds s.clock_limit)

lemma end_laws (hc : 0 < c) (q : FarScale F P h L β) :
    ∀ᶠ i in F, let z := endZ c L h P u i
              0 < z.1 ∧ 0 < z.2.1.m ∧ z.2.1.g = 1 ∧ 0 < z.2.2 ∧
                UpperArc.field c z = P i ∧ Equator.height c z = u i := by
  have hr : Peak.Represents F P h c (family c L h P) := Peak.represents hc q.pos
  filter_upwards [hr.laws hc s.pos,q.pos,q.unit,s.endpoint,s.pos] with i hi hl hg ht hp
  refine ⟨hi.1,div_pos hp hl,hg,ht.1,hi.2.2.1,?_⟩
  change (1/clock h u i)/(c*(zoom (family c L h P i)).1.m)^2 = u i
  rw [hi.2.2.2]
  exact ht.2

lemma far_phase (hk : 0 ≤ k) (q : FarScale F P h L β) :
    ∀ᶠ i in F, Bstar (P i).k < (P i).B := by
  have hr : Regular k (1/1) := ⟨by norm_num,by unfold base;positivity⟩
  have ht := (s.finite_cut hr).large_chart 1 q.small q.ratio q.slow
  filter_upwards [ht.eventually (Far.phase_near one_pos a k β (1/1)),q.positive,s.pos]
    with i hi hB hp
  have hh := (hi ⟨div_pos hB.1 one_pos,div_pos hp hB.1⟩).1
  rwa [Far.coords_field one_pos hB.1 hp hB.2] at hh

end Escape
end CrossZero.UpperArc
