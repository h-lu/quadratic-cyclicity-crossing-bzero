module

public import CrossZero.BandUniform
public import CrossZero.ReflectTest
public import CrossZero.Phase

@[expose] public section

/-! A single fixed smallness neighborhood suffices on the whole
span below a closing turn in a finite physical band. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Saddle
variable {C ε Q R : ℝ} {p : Params}

lemma Band.rev' (h : Band C ε p Q) : Band C ε (rev p) Q := by
  refine ⟨?_,h.2⟩
  change |-p.α * Real.sqrt Q| ≤ C
  rw [neg_mul,abs_neg]
  exact h.1

lemma Estimates.both (h : Estimates 1 p Q) (h' : Estimates 1 (rev p) Q)
    (hv : p.passes Q) (hz : p.D 1 Q = 0) (hm : 0 < p.phaseDefect)
    (hd : 2*|p.δ| ≤ p.phaseDefect) : p.directed Q := by
  rcases le_total 0 p.α with ha|ha
  · exact h.2 hv hz ha hm hd
  refine rev_directed.mp (h'.2 (rev_passes hv) ?_ (neg_nonneg.mpr ha) ?_ ?_)
  · rw [rev_D,Pi.neg_apply,hz,neg_zero]
  · rwa [rev_phase]
  rw [rev_phase,show (rev p).δ = -p.δ from rfl,abs_neg]
  exact hd

lemma Estimates.small (h : Estimates 1 p R) (hr : 256 < R) (hx : p.root R) :
    2*|p.δ| ≤ p.phaseDefect := by
  have he : inverse R < 1/2 := by
    rw [inverse,one_div]
    apply (inv_lt_inv₀ (Real.sqrt_pos_of_pos (by linarith : 0 < R)) (by norm_num)).mpr
    exact (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 2)).mpr (by linarith)
  have hp : 0 ≤ p.phaseDefect := by unfold Params.phaseDefect;positivity
  have ht := h.1 hx
  rw [pow_one] at ht
  linarith [mul_le_mul_of_nonneg_right he.le hp]

theorem band_orientation (C : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), ∀ R : ℝ, Band C ε p R →
      p.root R → IsolatedZero p.f R → ∀ Q : ℝ, M < Q → Q ≤ R → p.passes Q →
      p.D 1 Q = 0 → p.directed Q := by
  obtain ⟨M,hM,h⟩ := uniform_estimates C he 1
  refine ⟨M,hM,?_⟩
  filter_upwards [h,rev_origin.eventually h,Params.phase_positive] with p hp hp' hs R hv hx hi Q hq hr ho hz
  have hh : 256 < R := (hM.trans_lt hq).trans_le hr
  have hb := hv.inward he' (by linarith) hr
  exact (hp _ hq hb).both (hp' _ hq hb.rev') ho hz (hs R (by linarith) hx hi)
    ((hp _ (hq.trans_le hr) hv).small hh hx)

end CrossZero.UpperArc
