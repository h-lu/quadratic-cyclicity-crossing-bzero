module

public import CrossZero.PowerReturn

@[expose] public section

/-! Signs of the two half-widths before the bottom hit. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power

variable {S : Data} {Q T σ : ℝ} {γ : ℝ → Plane}

lemma before_bottom (hQ : Band S Q) (hσ : σ^2 = 1) (ht : 0 < T)
    (hd : Segment (σ • (ref S).field) γ T) (hz : γ 0 = upperTurn 0 Q)
    (hn : ∀ t ∈ Ioo 0 T, ¬Bottom (γ t)) :
    ∀ t ∈ Icc 0 T, σ * (γ t).1 ≤ 0 := by
  let f := fun t => σ * (γ t).1
  have hf (t) (h : t ∈ Icc 0 T) : HasDerivAt f (force S (q (γ t)) - S.d/2*(γ t).1^2) t := by
    have hx := (deriv_x (hd t h)).const_mul σ
    rw [QuadField.eval_smul,ref_eval] at hx
    simpa only [f,Prod.smul_fst,smul_eq_mul,← mul_assoc,← sq,hσ,one_mul] using hx
  have hf₀ : f 0 = 0 := by simp [f,hz,upperTurn]
  have h₀ : force S (q (γ 0)) - S.d/2*(γ 0).1^2 < 0 := by
    rw [hz,q_upperTurn]
    simpa only [upperTurn,neg_zero,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using
      hQ.basic.high (show 2 < Q by linarith [hQ.large]) hQ.upper
  intro t h
  change f t ≤ 0
  by_contra! hp
  have h' := h.1.lt_of_ne (by rintro rfl; linarith)
  obtain ⟨s,hs,hs'⟩ := ((Chords.signs_of_deriv_neg (hf 0 (left_mem_Icc.mpr ht.le)) h₀).2.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT h'))).exists
  obtain ⟨u,hu',he,hg,_⟩ := first_up hs'.2 (hs.trans_eq hf₀) hp
    (fun r hr => hf r ⟨hs'.1.le.trans hr.1,hr.2.trans h.2⟩)
  have hu₀ : u ∈ Ioo 0 T := ⟨hs'.1.trans hu'.1,hu'.2.trans_le h.2⟩
  have hne : σ ≠ 0 := by intro he'; rw [he'] at hσ; norm_num at hσ
  have hx : (γ u).1 = 0 := (mul_eq_zero.mp he).resolve_left hne
  have hl : 1/2 ≤ q (γ u) := le_of_not_gt fun hl => hn u hu₀ ⟨hx,hl⟩
  have hK := level_traps hQ hd hz u (Ioo_subset_Icc_self hu₀)
  have hh : 4 < q (γ u) := by
    by_contra! h'
    have := level_wide hQ hK hl h'
    rw [hx,abs_zero] at this
    linarith
  rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hg
  exact (hQ.basic.high (show 2 < q (γ u) by linarith) (level_strict hQ hK).2).not_ge hg

theorem signed_width (hQ : Band S Q) (hσ : σ^2 = 1) (ht : 0 < T)
    (hd : Segment (σ • (ref S).field) γ T) (hz : γ 0 = upperTurn 0 Q)
    (hn : ∀ t ∈ Ioo 0 T, ¬Bottom (γ t)) (t) (hs : t ∈ Icc 0 T) :
    σ * (γ t).1 + width S (V S Q) (q (γ t)) = 0 := by
  have h := before_bottom hQ hσ ht hd hz hn t hs
  have h₁ : |σ| = 1 := by simpa [hσ] using (Real.sqrt_sq_eq_abs σ).symm
  rw [level_width hQ.basic (level_traps hQ hd hz t hs)]
  have he := abs_of_nonpos h
  rw [abs_mul,h₁,one_mul] at he
  linarith

end CrossZero.Power
