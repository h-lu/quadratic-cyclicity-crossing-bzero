module

public import CrossZero.WindowCritical

@[expose] public section

/-! Reflection preserves open passage and every order of the test.
It can therefore be chosen once for the whole interval. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Saddle
variable {C Q R σ M : ℝ} {p : Params}

lemma trans_flip (h : p.transShot σ Q) : (rev p).transShot (-σ) Q := by
  obtain ⟨u,hu,γ,hd,h₀,hb,hn⟩ := h.2.2.1
  refine ⟨h.1,neg_ne_zero.mpr h.2.1,⟨u,hu,Params.reflect ∘ γ,fun t ht => reflect_deriv (hd t ht),
    ?_,⟨neg_eq_zero.mpr hb.1,hb.2⟩,fun t ht he => hn _ ht ⟨neg_eq_zero.mp he.1,he.2⟩⟩,?_⟩
  · simp [h₀,Params.reflect,upperTurn,rev,Params.δ,neg_div]
  rw [← reflect_shot,h.endpoint,Params.field,Y_eval]
  have hp := h.2.2.2
  rw [h.endpoint,Params.field,Y_eval] at hp
  simpa [rev,Params.k,Params.B,Params.α,Params.b,Params.δ] using hp

lemma OpenSpan.flip (h : OpenSpan p Q R) : OpenSpan (rev p) Q R := by
  refine ⟨h.1,fun t ht => ?_⟩
  obtain ⟨hr,hl,hu⟩ := h.2 t ht
  exact ⟨Peak.regular_rev hr,by simpa only [neg_neg] using trans_flip hu,trans_flip hl⟩

lemma Window.flip (h : Window C p Q) : Window C (rev p) Q := by
  refine ⟨?_,h.2⟩
  change |-p.α*Real.sqrt Q| ≤ C
  rw [neg_mul,abs_neg]
  exact h.1

lemma SmallDrift.flip (h : SmallDrift p) : SmallDrift (rev p) := by
  rw [SmallDrift,rev_phase,show (rev p).δ = -p.δ from rfl,abs_neg]
  exact h

lemma order_rev (p : Params) (d Q : ℝ) : zeroOrder ((rev p).D d) Q = zeroOrder (p.D d) Q := by
  rw [rev_D]
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp only [le_zeroOrder,iteratedDeriv_neg,neg_eq_zero]

lemma WindowRule.count (h : WindowRule C M p) (hM : 256 ≤ M)
    (ha : 0 ≤ p.α) (hd : SmallDrift p) (ho : OpenSpan p Q R)
    (hQ : M < Q) (hw : Window C p R)
    (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Icc Q R ∧ p.D 1 t = 0) :
    ∑ t ∈ s, zeroOrder (p.D 1) t ≤ 2 := by
  have hc : ContinuousOn (p.D 1) (Icc Q R) :=
    fun t ht => ((ho.2 t ht).D_smooth 1).here.continuousAt.continuousWithinAt
  apply critical_last_count (β := p.signedPhase) hc _ s hs
  intro t ht
  exact h t R (hQ.trans_le ht.1) (hw.inward (by linarith [ht.1]) ht.2) ha hd (ho.restrict ht)

lemma WindowRule.either (h : WindowRule C M p) (hr : WindowRule C M (rev p)) (hM : 256 ≤ M)
    (hd : SmallDrift p) (ho : OpenSpan p Q R) (hQ : M < Q) (hw : Window C p R)
    (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Icc Q R ∧ p.D 1 t = 0) :
    ∑ t ∈ s, zeroOrder (p.D 1) t ≤ 2 := by
  rcases le_total 0 p.α with ha|ha
  · exact h.count hM ha hd ho hQ hw s hs
  have hh := hr.count hM (neg_nonneg.mpr ha) hd.flip ho.flip hQ hw.flip s
    (fun t ht => ⟨(hs t ht).1,by rw [rev_D,Pi.neg_apply,(hs t ht).2,neg_zero]⟩)
  simpa only [order_rev] using hh

end CrossZero.UpperArc
