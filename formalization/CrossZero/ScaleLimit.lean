module

public import CrossZero.CompactScale

@[expose] public section

/-! Extract simultaneously convergent rescaled coefficients.
All three unscaled entries can approach zero at unrelated rates. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Scale
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {h b g L : ι → ℝ}
  {m β γ : ℝ}

structure Limit (F : Filter ι) (h b g L : ι → ℝ) (m β γ : ℝ) : Prop where
  small : Tendsto L F (𝓝 0)
  pos : ∀ᶠ i in F, 0 < L i
  main : Tendsto (fun i => h i/L i) F (𝓝 m)
  first : Tendsto (fun i => b i/L i) F (𝓝 β)
  second : Tendsto (fun i => g i/(L i)^2) F (𝓝 γ)
  nonneg : 0 ≤ m
  normalized : max m (max |β| |γ|) = 1

theorem select (hh : Tendsto h (U : Filter ι) (𝓝 0))
    (hb : Tendsto b (U : Filter ι) (𝓝 0)) (hg : Tendsto g (U : Filter ι) (𝓝 0))
    (hp : ∀ᶠ i in (U : Filter ι), 0 < h i) :
    ∃ L m β γ, Limit (U : Filter ι) h b g L m β γ := by
  let L := fun i => size (h i) (b i) (g i)
  have hl : Tendsto L (U : Filter ι) (𝓝 0) := by simpa [L,size] using hh.max (hb.abs.max hg.abs.sqrt)
  have hc := hp.mono fun i hi => bounds (b := b i) (g := g i) hi
  obtain ⟨m,hm,ht⟩ := ultra_limit isCompact_Icc (f := fun i => h i/L i) (hc.mono fun _ hi => hi.2.1)
  obtain ⟨β,_,hv⟩ := ultra_limit isCompact_Icc (f := fun i => b i/L i) (hc.mono fun _ hi => hi.2.2.1)
  obtain ⟨γ,_,hw⟩ := ultra_limit isCompact_Icc (f := fun i => g i/(L i)^2) (hc.mono fun _ hi => hi.2.2.2.1)
  refine ⟨L,m,β,γ,hl,hc.mono (fun _ hi => hi.1),ht,hv,hw,hm.1,?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq (ht.max (hv.abs.max hw.abs)) tendsto_const_nhds
    (hc.mono fun _ hi => hi.2.2.2.2)

namespace Limit
variable (s : Limit F h b g L m β γ)
include s

lemma positive (hm : 0 < m) :
    Tendsto (fun i => b i/h i) F (𝓝 (β/m)) ∧
    Tendsto (fun i => g i/(h i)^2) F (𝓝 (γ/m^2)) := by
  constructor
  · refine (s.first.div s.main hm.ne').congr' ?_
    filter_upwards [s.pos] with i hi
    exact div_div_div_cancel_right₀ hi.ne' _ _
  refine (s.second.div (s.main.pow 2) (pow_ne_zero 2 hm.ne')).congr' ?_
  filter_upwards [s.pos] with i hi
  rw [Pi.div_apply,div_pow]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hi.ne') _ _

lemma zero (hm : m = 0) : max |β| |γ| = 1 := by
  simpa only [hm,max_eq_right ((abs_nonneg β).trans (le_max_left |β| |γ|))] using s.normalized

lemma refine_second (hm : m = 0) (hg : 0 < γ) :
    let R := fun i => Real.sqrt (g i)
    Tendsto R F (𝓝 0) ∧ (∀ᶠ i in F, 0 < R i ∧ g i = (R i)^2) ∧
    Tendsto (fun i => h i/R i) F (𝓝 0) ∧ Tendsto (fun i => b i/R i) F (𝓝 (β/Real.sqrt γ)) := by
  intro R
  have hp : ∀ᶠ i in F, 0 < g i := by
    filter_upwards [s.second.eventually (lt_mem_nhds hg),s.pos] with i hi hL
    simpa only [zero_mul] using (lt_div_iff₀ (pow_pos hL 2)).mp hi
  have ht : Tendsto (fun i => R i/L i) F (𝓝 (Real.sqrt γ)) := by
    refine s.second.sqrt.congr' ?_
    filter_upwards [s.pos,hp] with i hi h₁
    rw [Real.sqrt_div h₁.le,Real.sqrt_sq hi.le]
  have hn := (Real.sqrt_pos_of_pos hg).ne'
  refine ⟨?_,hp.mono (fun i h' => ⟨Real.sqrt_pos_of_pos h',(Real.sq_sqrt h'.le).symm⟩),?_,?_⟩
  · have he := ht.mul s.small
    rw [mul_zero] at he
    exact he.congr' (s.pos.mono fun _ hi => div_mul_cancel₀ _ hi.ne')
  · have he := s.main.div ht hn
    rw [hm,zero_div] at he
    exact he.congr' (s.pos.mono fun _ hi => div_div_div_cancel_right₀ hi.ne' _ _)
  exact (s.first.div ht hn).congr' (s.pos.mono fun _ hi => div_div_div_cancel_right₀ hi.ne' _ _)

end Limit
end CrossZero.Scale
