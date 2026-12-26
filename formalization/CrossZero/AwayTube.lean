module

public import CrossZero.PoleRule

@[expose] public section

/-! The full positive sector away from the double angular root,
with no restriction on the orbit height. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q ε : ℝ} {p : Params} {U : Ultrafilter ι}

def Away (A ε : ℝ) (p : Params) := Wedge A p ∧
    ε*Real.sqrt p.k ≤ |(|p.α|)-2*Real.sqrt p.k|

lemma Away.flip (h : Away A ε p) : Away A ε (rev p) := by
  refine ⟨h.1.flip,?_⟩
  change ε*Real.sqrt p.k ≤ |(|-p.α|)-2*Real.sqrt p.k|
  rw [abs_neg];exact h.2

lemma Away.not_double [NeBot F] (hε : 0 < ε)
    (s : Escape F P (fun i => Real.sqrt (P i).k) u a 1)
    (hv : ∀ᶠ i in F, Away A ε (P i)) : |a| ≠ 2 := by
  have hh : ε ≤ |(|a|)-2| := by
    apply ge_of_tendsto ((s.tilt.abs.sub_const 2).abs)
    filter_upwards [s.pos,hv] with i hi ha
    rw [abs_div,abs_of_pos hi,show |(P i).α| / Real.sqrt (P i).k - 2 =
      (|(P i).α|-2*Real.sqrt (P i).k)/Real.sqrt (P i).k by field_simp,abs_div,abs_of_pos hi,
      le_div_iff₀ hi]
    exact ha.2
  intro h
  rw [h,sub_self,abs_zero] at hh
  exact hε.not_ge hh

theorem Away.rule (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)), Away A ε z.1 → TurnRule z.1 z.2 := by
  apply by_ultra_on
  intro U hU hv
  rcases Wedge.select hA (tendsto_fst.mono_left hU) (tendsto_snd.mono_left hU)
      (hv.mono fun _ h => h.1) with ⟨_,_,s⟩|⟨_,_,s⟩
  · exact s.rule
  exact s.simple_rule (Away.not_double hε s hv)

theorem Away.uniform (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), Away A ε p →
      ∀ Q : ℝ, M < Q → TurnRule p Q ∧ TurnRule (rev p) Q := by
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp (Away.rule hA hε)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  refine ⟨max 256 m,le_max_left ..,?_⟩
  filter_upwards [hS,rev_origin.eventually (eventually_mem_set.mpr hS)] with p hp hr hw Q hQ
  have hb := hm Q ((le_max_right _ _).trans hQ.le)
  exact ⟨hs (a := (p,Q)) ⟨hp,hb⟩ hw,hs (a := (rev p,Q)) ⟨hr,hb⟩ hw.flip⟩

theorem Away.tube (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ p in 𝓝 (0:Params), Away A ε p →
      N p.field H ρ ≤ regularBound p := by
  obtain ⟨M,hM,hu⟩ := Away.uniform hA hε
  refine ⟨captureRadius M,captureRadius_pos (by linarith),?_⟩
  filter_upwards [hu,TurnRule.mass hM,Params.tube_le_high (show 64 ≤ M by linarith)]
    with p hp hm ht hw
  exact ht.trans (hm (hp hw))

theorem Away.projection (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ ρ > 0, ∃ η > 0, ∀ B k α b δ : ℝ,
      Real.sqrt (B^2 + k^2 + α^2 + b^2 + δ^2) < η → 0 ≤ k → |α| ≤ A*Real.sqrt k → ε*Real.sqrt k ≤ |(|α|)-2*Real.sqrt k| →
        N (Y B k α b δ) H ρ ≤ bound B k α := by
  obtain ⟨ρ,hρ,h⟩ := Away.tube hA hε
  obtain ⟨η,hη,he⟩ := Params.eventually_iff.mp h
  refine ⟨ρ,hρ,η,hη,fun B k α b δ hn hk ha he' => ?_⟩
  exact (he (B,k,α,b,δ) hn ⟨⟨hk,ha⟩,he'⟩).trans (Nat.cast_le.mpr (regularBound_n _))

end CrossZero.UpperArc
