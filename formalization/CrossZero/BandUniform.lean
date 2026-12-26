module

public import CrossZero.InteriorBand

@[expose] public section

/-! Uniform critical orientation and drift estimates on physical bands. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

lemma by_ultra_on {ι : Type*} {F : Filter ι} {P Q : ι → Prop}
    (h : ∀ U : Ultrafilter ι, ↑U ≤ F → (∀ᶠ i in (U : Filter ι), P i) →
      ∀ᶠ i in (U : Filter ι), Q i) : ∀ᶠ i in F, P i → Q i := by
  by_contra hh
  have hn := not_eventually.mp hh
  push Not at hn
  obtain ⟨U,hU⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hn)
  obtain ⟨hl,hr⟩ := le_inf_iff.mp hU
  have he : ∀ᶠ i in (U : Filter ι), P i ∧ ¬Q i := le_principal_iff.mp hr
  obtain ⟨_,hi,hq⟩ := (he.and (h U hl (he.mono fun _ hi => hi.1))).exists
  exact hi.2 hq

namespace UpperArc
variable {C ε : ℝ}

def Estimates (N : ℕ) (p : Params) (Q : ℝ) :=
  (p.root Q → |p.δ| ≤ (inverse Q)^N * p.phaseDefect) ∧
  (p.passes Q → p.D 1 Q = 0 → 0 ≤ p.α → 0 < p.phaseDefect →
    2*|p.δ| ≤ p.phaseDefect → p.directed Q)

theorem estimates (C : ℝ) (he : 0 < ε) (N : ℕ) :
    ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)), Band C ε z.1 z.2 → Estimates N z.1 z.2 := by
  apply by_ultra_on
  intro U hU hv
  obtain ⟨a,k,s⟩ := Band.finite he (tendsto_fst.mono_left hU) (tendsto_snd.mono_left hU) hv
  exact (s.drift N).and s.direction

theorem uniform_estimates (C : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), ∀ Q : ℝ, M < Q →
      Band C ε p Q → Estimates N p Q := by
  obtain ⟨A,hA,B,hB,hs⟩ := mem_prod_iff.mp (estimates C he N)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  refine ⟨max 256 m,le_max_left ..,?_⟩
  filter_upwards [hA] with p hp Q hQ
  exact hs (a := (p,Q)) ⟨hp,hm _ ((le_max_right ..).trans hQ.le)⟩

end UpperArc
end CrossZero
