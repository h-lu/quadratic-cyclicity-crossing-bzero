module

public import CrossZero.WedgeRule
public import CrossZero.ProjectedPair

@[expose] public section

/-! The true tube count throughout the positive sector. There is
no upper restriction on Qmax. On the zero signed phase the same
argument gives one instead of two. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q : ℝ} {p : Params} {U : Ultrafilter ι}

def regularBound (p : Params) : ℕ := if p.signedPhase = 0 then 1 else 2

lemma regularBound_le (p : Params) : regularBound p ≤ 2 := by
  unfold regularBound;split <;> decide

lemma regularBound_n (p : Params) : regularBound p ≤ p.n := by
  by_cases hh : p.signedPhase = 0
  · rw [regularBound,ite_eq_left hh,Params.n,bound]
    split_ifs <;> decide
  have ha : p.α ≠ 0 := left_ne_zero_of_mul hh
  have hb : p.B ≠ Bstar p.k := sub_ne_zero.mp (right_ne_zero_of_mul hh)
  rw [regularBound,ite_eq_right hh,Params.n,bound]
  split_ifs <;> first | decide | tauto

lemma TurnRule.mass (hM : 256 ≤ M) :
    ∀ᶠ p in 𝓝 (0:Params), (∀ Q : ℝ, M < Q → TurnRule p Q ∧ TurnRule (rev p) Q) →
      p.isolatedMass M ≤ regularBound p := by
  filter_upwards [Params.phase_positive,Params.high_counted_rolle] with p hp hr h
  apply Params.isolatedMass_le_iff.mpr
  intro s hs
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨l,hl,r,hr',_,_,ht,u,hu,hc⟩ := hr 1 one_ne_zero s he fun x hx =>
    ⟨hM.trans_lt (hs _ hx).1,(hs _ hx).2.1⟩
  obtain ⟨hv,hx,hi⟩ := hs _ hr'
  have hd : SmallDrift p := ⟨hp r (by linarith) hx hi,(h _ hv).1.1 hx⟩
  have hcont : ContinuousOn (p.D 1) (Icc l r) :=
    fun Q hQ => ((ht Q hQ).D_smooth 1).here.continuousAt.continuousWithinAt
  have hh (Q) (hQ : Q ∈ Icc l r) (hz : p.D 1 Q = 0) : p.signedPhase*deriv (p.D 1) Q < 0 := by
    obtain ⟨h₁,h₂⟩ := h _ ((hs _ hl).1.trans_le hQ.1)
    exact h₁.both h₂ (ht Q hQ).passes hd hz
  unfold regularBound
  split
  next hz =>
    have he : u = ∅ := by
      by_contra hn
      obtain ⟨Q,hQ⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have hj := hh _ (hu Q hQ).1 (hu Q hQ).2
      rw [hz,zero_mul] at hj
      exact hj.false
    simpa [he] using hc
  exact hc.trans ((add_le_add_left (oriented_count hcont hh u hu) _).trans (by norm_num))

theorem Wedge.tube (hA : A ∈ Ico (0:ℝ) 2) :
    ∃ ρ > 0, ∀ᶠ p in 𝓝 (0:Params), Wedge A p →
      N p.field H ρ ≤ regularBound p := by
  obtain ⟨M,hM,hu⟩ := Wedge.uniform hA
  refine ⟨captureRadius M,captureRadius_pos (by linarith),?_⟩
  filter_upwards [hu,TurnRule.mass hM,Params.tube_le_high (show 64 ≤ M by linarith)]
    with p hp hm ht hw
  exact ht.trans (hm (hp hw))

theorem Wedge.projection (hA : A ∈ Ico (0:ℝ) 2) :
    ∃ ρ > 0, ∃ η > 0, ∀ B k α b δ : ℝ,
      Real.sqrt (B^2 + k^2 + α^2 + b^2 + δ^2) < η → 0 ≤ k → |α| ≤ A*Real.sqrt k →
        N (Y B k α b δ) H ρ ≤ bound B k α := by
  obtain ⟨ρ,hρ,h⟩ := Wedge.tube hA
  obtain ⟨η,hη,he⟩ := Params.eventually_iff.mp h
  refine ⟨ρ,hρ,η,hη,fun B k α b δ hn hk ha => ?_⟩
  exact (he (B,k,α,b,δ) hn ⟨hk,ha⟩).trans (Nat.cast_le.mpr (regularBound_n _))

end CrossZero.UpperArc
