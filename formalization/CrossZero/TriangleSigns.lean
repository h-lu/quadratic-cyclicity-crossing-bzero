module

public import CrossZero.TriangleTests

@[expose] public section

/-! The heights can all be put above an arbitrary prescribed M<U.
First fix the tests at U, then take the defect sufficiently small. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

variable {S : Data} {M Q r t L R K D : ℝ}

variable {U : ℝ}

def Signs (S : Data) (M : ℝ) :=
  ∃ b D L Q T : ℝ, 0 < D ∧ M < L ∧ L < Q ∧ Q < T ∧ T < S.U ∧
    A S 1 b D M < 0 ∧ 0 < A S 1 b D L ∧ A S 1 b D Q < 0 ∧ 0 < A S 1 b D T

lemma choose_mid (hp : 0 < U) (hu : M < U) (K : ℝ) :
    ∃ t ∈ Ioo (U/2) U, gain_test U t K ∧
      ∃ L ∈ Ioo M U, 2*U*((1-L/U)^2 + 0) < (1-t/U)^2 := by
  obtain ⟨t,ht,he⟩ := Melnikov.log_cut (half_lt_self hp) (64*((K+9)*(2*U^3)))
  refine ⟨t,ht,by unfold gain_test; linarith,?_⟩
  have hc : Continuous (fun L => 2*U*((1-L/U)^2 + 0)) := by fun_prop
  have hh : 2*U*((1-U/U)^2 + 0) < (1-t/U)^2 := by
    rw [div_self hp.ne']
    have hn := sub_pos.mpr ((div_lt_one hp).mpr ht.2)
    simpa using sq_pos_of_pos hn
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hu)).and
    ((hc.continuousAt.eventually (gt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds)).exists

lemma choose_late (hp : 0 < U) (hu : L < U) (hd : 0 < D) :
    ∃ R ∈ Ioo L U, 0 < 1-R/U ∧ 1-R/U ≤ 1 ∧ 2*(1-R/U)^4 ≤ 1/2 ∧
      16*U*(1-R/U) ≤ 1 ∧ 32*U^4*(1-R/U) < D := by
  have hc : Continuous (fun R => 1-R/U) := by fun_prop
  have hf : Tendsto (fun R => 1-R/U) (𝓝[<] U) (𝓝 0) := by
    simpa only [div_self hp.ne',sub_self] using
      ((hc.tendsto U).mono_left (nhdsWithin_le_nhds (s := Iio U)))
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), t < 1 ∧ 2*t^4 < 1/2 ∧ 16*U*t < 1 ∧ 32*U^4*t < D := by
    have ha : Continuous (fun t : ℝ => 2*t^4) := by fun_prop
    have hb : Continuous (fun t : ℝ => 16*U*t) := by fun_prop
    have he : Continuous (fun t : ℝ => 32*U^4*t) := by fun_prop
    exact (eventually_lt_nhds zero_lt_one).and
      ((ha.continuousAt.eventually (gt_mem_nhds (by norm_num))).and
       ((hb.continuousAt.eventually (gt_mem_nhds (by norm_num))).and
        (he.continuousAt.eventually (gt_mem_nhds (by simpa using hd)))))
  obtain ⟨R,hr,h₁,h₂,h₃,h₄⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hu)).and
    (hf.eventually hh)).exists
  exact ⟨R,hr,sub_pos.mpr ((div_lt_one hp).mpr hr.2),h₁.le,h₂.le,h₃.le,h₄⟩

theorem signs_near (hm : 4 < M) (hu : M < U) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∀ S : Data, S.U = U → gap S = x → Window S M → Signs S M := by
  have hp : 0 < U := by linarith
  let K := U/(1-M/U)^2 + 1
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨t,ht,hh,L,hl,he⟩ := choose_mid hp hu K
  have ha := allowance_mem (show 0 < L by linarith [hl.1]) hl.2
  obtain ⟨R,hr,h₁,h₂,h₃,h₄,h₅⟩ := choose_late hp hl.2 ha.1
  have hc : Continuous (fun x => 2*U*((1-L/U)^2 + x)) := by fun_prop
  have hd : Continuous (fun x => U/(U-1)+x*K) := by fun_prop
  have hb : U/(U-1)+0*K < 2 := by
    rw [zero_mul,add_zero]
    exact (div_lt_iff₀ (by linarith : 0 < U-1)).mpr (by linarith)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he),
    hd.continuousAt.eventually (gt_mem_nhds hb),eventually_lt_nhds (sq_pos_of_pos h₁)]
    with x hx hx' hx'' S hU hg h
  subst U x
  have hneg := initial_neg h (show S.U / side S M ^ 2 < K by unfold K side; linarith)
  obtain ⟨hpos,hs⟩ := upper_pair h hk hl.1 hl.2 ht.1 ht.2 hh hx.le
  have hn := late_neg h (hl.1.trans hr.1).le hr.2 h₁ h₂ h₃ h₄ rfl hx''.le h₅ hk
  have hw : -2 ≤ intercept S K := neg_le_neg hx'.le
  obtain ⟨E,Q,T,hE,hQ,hT,hT',ha',hb',hc',hd'⟩ :=
    alternating h.saddle hl.1 hr.1 hr.2 (mul_pos h.above ha.1)
      ((mul_le_of_le_one_right h.above.le ha.2).trans h.below) hw hneg hpos hn hs
  exact ⟨_,E,L,Q,T,hE,hl.1,hQ,hT,hT',ha',hb',hc',hd'⟩

end CrossZero.Power.Upper.Triangle
