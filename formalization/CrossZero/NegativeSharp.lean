module

public import CrossZero.NegativeSigns

@[expose] public section

/-! Two hyperbolic cycles in every prescribed neighbourhood of the
fixed finite chain, with both B and k fixed in the original field. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero
namespace Power.Negative

theorem realize_pair {d ε : ℝ} (h : small d) (hε : 0 < ε)
    {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (base (-d/2)), P p) :
    ∃ p : Params, P p ∧ p.B = -d/2 ∧ p.k = 0 ∧ Realizes p.field (chain (d/2)) 2 ε := by
  obtain ⟨M,hM,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (converge h hε)
  obtain ⟨L,R,T,l,β,D,hL,hR,hT,ht,hl,hu,h₁,h₂,h₃⟩ := three_signs h hM
  have hc (t) (hm : t ∈ Icc L T) :
      Band (data d l) t ∧
      cycleHausdorffDist ((ref (data d l)).rootOrbit t) (chain (d/2)) < ε := by
    have hb := Band.between hl hu hm
    exact ⟨hb,he (show t ∈ Ioo M (top d) from ⟨hL.trans_le hm.1,hm.2.trans_lt ht⟩) l hb⟩
  have href : ref (data d l) = base (-d/2) := by simp [ref,data,base]
  rw [← href] at hp
  have ha : ∀ i : Fin 2, ![L,R] i < ![R,T] i ∧
      A (data d l) (coeff d) (-2-β) (-D/(1-d)) (![L,R] i) *
        A (data d l) (coeff d) (-2-β) (-D/(1-d)) (![R,T] i) < 0 := by
    intro i
    fin_cases i
    · exact ⟨hR,mul_neg_of_pos_of_neg h₁ h₂⟩
    · exact ⟨hT,mul_neg_of_neg_of_pos h₂ h₃⟩
  have hb : ∀ i j : Fin 2, i < j → ![R,T] i ≤ ![L,R] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact False.elim (by revert hij; decide)
  have hc' : ∀ i : Fin 2, ∀ t ∈ Icc (![L,R] i) (![R,T] i), Band (data d l) t ∧
      cycleHausdorffDist ((ref (data d l)).rootOrbit t) (chain (d/2)) < ε := by
    intro i t h'
    fin_cases i
    · exact hc t ⟨h'.1,h'.2.trans hT.le⟩
    · exact hc t ⟨hR.le.trans h'.1,h'.2⟩
  obtain ⟨p,hp',hB,hk,hγ⟩ := realize_signs hb ha hc' hp
  exact ⟨p,hp',hB,by simpa [data] using hk,hγ⟩

theorem sharp {d : ℝ} (h : small d) : SharpAt (-d/2) 2 := by
  intro ε hε
  have hp : ∀ᶠ p in 𝓝 (base (-d/2)), ‖p.field-X_B (-d/2)‖ < ε := by
    simpa [dist_eq_norm] using (Params.field_continuous.tendsto (base (-d/2))).eventually
      (ball_mem_nhds _ hε)
  obtain ⟨p,hp',hB,_,hγ⟩ := realize_pair h hε hp
  refine ⟨p.field,(Y_p20 _ _ _ _ _).trans hB,hp',?_⟩
  rw [boundary,ite_eq_left (by linarith [h.1] : -d/2 < 0),show -(-d/2) = d/2 by ring]
  exact hγ

end Power.Negative

/-- The negative-base attainment in Theorem 1 on an explicit interval. -/
theorem negative_sharp {B : ℝ} (hl : -1/64 ≤ B) (hu : B < 0) : SharpAt B 2 := by
  have hs : Power.Negative.small (-2*B) := ⟨by linarith,by linarith⟩
  simpa only [show -(-2*B)/2 = B by ring] using Power.Negative.sharp hs

theorem negative_sharp_sequence {B : ℝ} (hl : -1/64 ≤ B) (hu : B < 0) :
    ∃ X : ℕ → QuadField, (∀ j, (X j).p20 = B) ∧
      Tendsto X atTop (𝓝 (X_B B)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) (chain (-B)) 2 ε := by
  simpa only [boundary,ite_eq_left hu] using sharpAt_iff_sequence.mp (negative_sharp hl hu)

theorem two_le_cyclicity_negative {B : ℝ} (hl : -1/64 ≤ B) (hu : B < 0) :
    2 ≤ cyclicity B := (negative_sharp hl hu).le_cyclicity

end CrossZero
