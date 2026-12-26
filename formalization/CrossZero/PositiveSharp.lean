module

public import CrossZero.PositiveLimit
public import CrossZero.NegativeSharp

@[expose] public section

/-! Attainment at every fixed base in an explicit interval about zero. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero
namespace Power.Positive

variable {t ε : ℝ}

lemma ref_tendsto (t : ℝ) : Tendsto (fun S => ref (data t S)) atTop (𝓝 (base (t/2))) := by
  have he (S) : ref (data t S) = (t/2,(Melnikov.ref S).2) := by
    simp [ref,data,Melnikov.ref]
  simp_rw [he]
  exact tendsto_const_nhds.prodMk_nhds Melnikov.ref_tendsto.snd_nhds

theorem realize_three (h : small t) (hε : 0 < ε) {P : Params → Prop}
    (hp : ∀ᶠ p in 𝓝 (base (t/2)), P p) :
    ∃ p : Params, P p ∧ p.B = t/2 ∧ p.k < 0 ∧ Realizes p.field H 3 ε := by
  obtain ⟨M,hM,hd⟩ := converge h hε
  obtain ⟨S,⟨b,δ,L,Q,R,hl,hq,hr,hs,h₀,h₁,h₂,h₃⟩,hP⟩ := ((four_signs h hM).and
    ((ref_tendsto t).eventually (eventually_eventually_nhds.mpr hp))).exists
  have hc (r : ℝ) (hm : r ∈ Icc M R) :
      Band (data t S) r ∧ cycleHausdorffDist ((ref (data t S)).rootOrbit r) H < ε :=
    ⟨band h (hM.mono hm.1) (hm.2.trans_lt hs),hd r hm.1 S (hm.2.trans_lt hs)⟩
  have ha : ∀ i : Fin 3, ![M,L,Q] i < ![L,Q,R] i ∧
      A (data t S) 1 b δ (![M,L,Q] i) * A (data t S) 1 b δ (![L,Q,R] i) < 0 := by
    intro i
    fin_cases i
    · exact ⟨hl,mul_neg_of_neg_of_pos h₀ h₁⟩
    · exact ⟨hq,mul_neg_of_pos_of_neg h₁ h₂⟩
    · exact ⟨hr,mul_neg_of_neg_of_pos h₂ h₃⟩
  have hb : ∀ i j : Fin 3, i < j → ![L,Q,R] i ≤ ![M,L,Q] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact hq.le | exact False.elim (by revert hij; decide)
  have hc' : ∀ i : Fin 3, ∀ r ∈ Icc (![M,L,Q] i) (![L,Q,R] i), Band (data t S) r ∧
      cycleHausdorffDist ((ref (data t S)).rootOrbit r) H < ε := by
    intro i r h'
    fin_cases i
    · exact hc r ⟨h'.1,h'.2.trans (hq.trans hr).le⟩
    · exact hc r ⟨hl.le.trans h'.1,h'.2.trans hr.le⟩
    · exact hc r ⟨(hl.trans hq).le.trans h'.1,h'.2⟩
  obtain ⟨p,hp',hB,hk,hγ⟩ := realize_signs hb ha hc' hP
  have hS : 1 < S := by linarith [hM.one h]
  exact ⟨p,hp',by simpa [data] using hB,hk.trans_lt (neg_neg_of_pos (Melnikov.c_pos hS)),hγ⟩

theorem sharp (h : small t) : SharpAt (t/2) 3 := by
  intro ε hε
  have hp : ∀ᶠ p in 𝓝 (base (t/2)), ‖p.field-X_B (t/2)‖ < ε := by
    simpa [dist_eq_norm] using (Params.field_continuous.tendsto (base (t/2))).eventually
      (ball_mem_nhds _ hε)
  obtain ⟨p,hp',hB,_,hγ⟩ := realize_three h hε hp
  refine ⟨p.field,(Y_p20 _ _ _ _ _).trans hB,hp',?_⟩
  rw [boundary,ite_eq_right (not_lt_of_ge (half_pos h.1).le)]
  exact hγ

end Power.Positive

theorem positive_sharp {B : ℝ} (hl : 0 < B) (hu : B ≤ 1/64) : SharpAt B 3 := by
  have hs : Power.Positive.small (2*B) := ⟨by linarith,by linarith⟩
  simpa only [show 2*B/2 = B by ring] using Power.Positive.sharp hs

theorem positive_sharp_sequence {B : ℝ} (hl : 0 < B) (hu : B ≤ 1/64) :
    ∃ X : ℕ → QuadField, (∀ j, (X j).p20 = B) ∧
      Tendsto X atTop (𝓝 (X_B B)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) H 3 ε := by
  simpa only [boundary,ite_eq_right hl.not_gt] using sharpAt_iff_sequence.mp (positive_sharp hl hu)

theorem three_le_cyclicity_positive {B : ℝ} (hl : 0 < B) (hu : B ≤ 1/64) :
    3 ≤ cyclicity B := (positive_sharp hl hu).le_cyclicity

theorem fixed_sharp {B : ℝ} (hb : |B| ≤ 1/64) : SharpAt B (fixedCount B) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  rcases lt_trichotomy B 0 with hn|rfl|hp
  · rw [fixedCount,ite_eq_left hn]
    exact negative_sharp (by linarith) hn
  · simpa [fixedCount] using zero_sharp
  · rw [fixedCount,ite_eq_right hp.not_gt]
    exact positive_sharp hp hu

theorem fixed_lower {B : ℝ} (hb : |B| ≤ 1/64) : fixedCount B ≤ cyclicity B :=
  (fixed_sharp hb).le_cyclicity

theorem fixed_sharp_sequence {B : ℝ} (hb : |B| ≤ 1/64) :
    ∃ X : ℕ → QuadField, (∀ j, (X j).p20 = B) ∧
      Tendsto X atTop (𝓝 (X_B B)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) (boundary B) (fixedCount B) ε :=
  sharpAt_iff_sequence.mp (fixed_sharp hb)

theorem ProjectionUpper.theorem1 (h : ProjectionUpper) : Theorem1 := by
  apply h.theorem1_iff.mpr
  filter_upwards [ball_mem_nhds (0:ℝ) (show (0:ℝ)<1/64 by norm_num)] with B hb
  exact fixed_sharp (le_of_lt (by simpa using hb))

end CrossZero
