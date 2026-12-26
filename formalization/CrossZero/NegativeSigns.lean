module

public import CrossZero.NegativeInverse

@[expose] public section

/-! Three sign tests arbitrarily close to the finite chain, obtained by
first fixing the linear drift and then choosing one constant drift. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Negative

variable {d l Q β D m : ℝ}

def test (d l β D Q : ℝ) := A (data d l) (coeff d) (-2-β) (-D/(1-d)) Q

lemma positive_first (h : small d) (hb : Band (data d l) Q) (hβ : 0 < β)
    (he : β*massMax d < d*(-pot d Q)) (hD : 0 < D) :
    0 < test d l β D Q := by
  rw [test,variation_formula h hb]
  have h₁ := mul_le_mul_of_nonneg_left (mass_upper h hb) hβ.le
  have h₂ := mul_le_mul_of_nonneg_left (tail_lower h hb)
    (mul_pos h.1 (neg_pos.mpr (pot_neg h hb.pos hb.upper))).le
  have h₃ := inverse_nonneg (S := data d l) hb.basic.lp (band_le h hb) Q
  exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hD.le h₃)

lemma negative_middle (h : small d) (hb : Band (data d l) Q) (hβ : 0 < β)
    (he : √(d*(-pot d Q))*tailMax d < β/2)
    (hm : m ∈ Ioo (0:ℝ) (1/2)) (hf : pot d Q < pot d m) :
    test d l β (β*m/2) Q < 0 := by
  rw [test,variation_formula h hb]
  have h₁ := (tail_upper h hb).trans_lt he
  have h₂ := mul_le_mul_of_nonneg_left (mass_lower h hb) hβ.le
  have h₃ := mul_le_mul_of_nonneg_left (inverse_upper h hb hm hf)
    (show 0 ≤ β*m/2 by have := hm.1; positivity)
  rw [show β*m/2*(1/m*mass (data d l) Q) = β/2 * mass (data d l) Q by
    have := hm.1; field_simp] at h₃
  linarith

lemma positive_last (h : small d) (hb : Band (data d l) Q) (hβ : 0 < β) (hD : 0 < D)
    (he : β*massMax d/D < inverse (data d l) Q) : 0 < test d l β D Q := by
  rw [test,variation_formula h hb]
  have h₁ := mul_le_mul_of_nonneg_left (mass_upper h hb) hβ.le
  have h₂ := mul_pos (mul_pos h.1 (neg_pos.mpr (pot_neg h hb.pos hb.upper)))
    (zero_lt_one.trans_le (tail_lower h hb))
  linarith [(div_lt_iff₀ hD).mp he]

lemma tail_small (h : small d) (hβ : 0 < β) :
    ∀ᶠ Q in 𝓝[<] (top d), √(d*(-pot d Q))*tailMax d < β/2 := by
  have ht : Tendsto (fun Q => √(d*(-pot d Q))*tailMax d) (𝓝[<] (top d)) (𝓝 0) := by
    simpa using (((pot_last h).neg.const_mul d).sqrt.mul_const (tailMax d))
  exact ht.eventually (gt_mem_nhds (half_pos hβ))

theorem three_signs (h : small d) {M : ℝ} (hM : M < top d) :
    ∃ L R T l β D : ℝ, M < L ∧ L < R ∧ R < T ∧ T < top d ∧
      Band (data d l) L ∧ Band (data d l) T ∧
      0 < test d l β D L ∧ test d l β D R < 0 ∧ 0 < test d l β D T := by
  obtain ⟨L,hL,hL'⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT (max_lt hM (top_pos h)))).and (eventually_band h)).exists
  have hn := mul_pos h.1 (neg_pos.mpr (pot_neg h
    ((le_max_right _ _).trans_lt hL.1) hL.2))
  have hb : Tendsto (fun β : ℝ => β * massMax d) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (massMax d)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨β,hβ,he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hb.eventually (gt_mem_nhds hn))).exists
  change 0 < β at hβ
  obtain ⟨R,hR,hR',hR''⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT hL.2)).and ((eventually_band h).and (tail_small h hβ))).exists
  have hn' := pot_neg h (((le_max_right _ _).trans_lt hL.1).trans hR.1) hR.2
  have hc : Tendsto (pot d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [pot_bottom h] using ((pot_cont h).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨m,hm,hf⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))).and (hc.eventually (lt_mem_nhds hn'))).exists
  let D := β*m/2
  have hD := half_pos (mul_pos hβ hm.1)
  obtain ⟨T,hT,hT',hT''⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT hR.2)).and ((eventually_band h).and
      (inverse_large h (β*massMax d/D)))).exists
  obtain ⟨l,hl,hr,ht,hi⟩ := (hL'.and (hR'.and (hT'.and hT''))).exists
  exact ⟨L,R,T,l,β,D,(le_max_left _ _).trans_lt hL.1,hR.1,hT.1,hT.2,hl,ht,
    positive_first h hl hβ he hD,negative_middle h hr hβ hR'' hm hf,
    positive_last h ht hβ hD hi⟩

end CrossZero.Power.Negative
