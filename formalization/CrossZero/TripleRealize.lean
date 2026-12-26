module

public import CrossZero.TripleMatch

@[expose] public section

/-! First fix B,k, then choose the magnitude and sign of α. The
drift is proportional to α and the adjustment of b is shared. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Power.Upper

variable {S : Data} {M L Q T b D : ℝ}

theorem four_signs (hM : 1024 ≤ M) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < 0 → Bstar x.2 < x.1 →
      ∃ S b D L Q T, Saddle S M ∧ ref S = base x ∧ 0 < D ∧
        M < L ∧ L < Q ∧ Q < T ∧ T < S.U ∧
        A S 1 b D M < 0 ∧ 0 < A S 1 b D L ∧ A S 1 b D Q < 0 ∧ 0 < A S 1 b D T := by
  have hm : 64 ≤ M := by linarith
  obtain ⟨K,D,L,R,hl,hr,hd,ht⟩ := Melnikov.three_tests hm
  have hL := hm.trans hl.le
  have hR := hL.trans hr.le
  have h₁ : 0 < Mixed.cross (Mixed.model K 0 M) 0 :=
    Mixed.cross_positive hm ((eventually_ge_atTop R).mono fun S h => (ht S h).1)
  have h₂ : Mixed.cross (Mixed.model K D L) 0 < 0 :=
    Mixed.cross_negative hL ((eventually_ge_atTop R).mono fun S h => (ht S h).2.1)
  have h₃ : 0 < Mixed.cross (Mixed.model K D R) 0 :=
    Mixed.cross_positive hR ((eventually_ge_atTop R).mono fun S h => (ht S h).2.2)
  filter_upwards [large_saddle hM (hl.trans hr),saddle_positive M K,dir_bound K D,
    signed_limit hm K 0,signed_limit hL K D,signed_limit hR K D,gap_bounds]
    with x hu hp hd' hh₁ hh₂ hh₃ hg hk hs
  obtain ⟨S,h,hU,he⟩ := hu hk hs
  have ha := (hh₁ hs S he h.1).1 h₁
  rw [mul_zero] at ha
  have hb := (hh₂ hs S he (h.band hl.le (hr.trans hU))).2 h₂
  have hc := (hh₃ hs S he (h.band (hl.trans hr).le hU)).1 h₃
  have hz : S.U = top x.2 := by
    obtain ⟨_,h'⟩ := base_params he
    have ht' := c_top hk (hg hs).1
    have hv : Melnikov.c S.U = Melnikov.c (top x.2) := h.2.2.1.symm.trans (h'.trans ht'.symm)
    have he' : 2 < top x.2 := by
      have hf := (hg hs).1
      have hq : -x.2*q₀ x.2 < 1/2 := by
        have hr' : q₀ x.2 < 2 :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith [Real.sqrt_pos.mpr hf])
        nlinarith [mul_lt_mul_of_pos_left hr' (neg_pos.mpr hk)]
      exact (lt_inv_comm₀ (by norm_num) (mul_pos (neg_pos.mpr hk) (q₀_pos x.2))).mpr
        (by simpa [one_div] using hq)
    have a := h.pos
    have b' := top_pos hk
    rw [Melnikov.c,Melnikov.c] at hv
    field_simp at hv
    have hn : 0 < S.U*top x.2-S.U-top x.2 := by
      nlinarith [mul_pos (show 0 < S.U-2 by linarith [h.low,h.high]) (sub_pos.mpr he')]
    apply eq_of_sub_eq_zero
    exact (mul_eq_zero.mp (show (S.U-top x.2)*(S.U*top x.2-S.U-top x.2) = 0 by
      linarith)).resolve_right hn.ne'
  obtain ⟨E,Q,T,hE,hQ,hT,hT',ha',hb',hc',hd''⟩ :=
    alternating h hl hr hU (mul_pos (hg hs).2.1 hd) hd'.2 hd'.1 ha hb hc (hp hk hs S h hz he)
  exact ⟨S,_,E,L,Q,T,h,he,hE,hl,hQ,hT,hT',ha',hb',hc',hd''⟩

lemma A_scale (h : Saddle S M) (σ b D Q : ℝ) :
    A S σ (σ*b) (σ*D) Q = σ*A S 1 b D Q := by
  have hd : damp S σ (σ*b) (σ*D) = fun r =>
      σ*damp S 1 b D r + 0*id r := by
    funext r
    unfold damp
    ring
  unfold A
  rw [hd,moment_linear h.basic.lp h.pos _ _ _ (damp_cont _ _ _ _) continuousOn_id,zero_mul,add_zero]

lemma scaled_pair (h : Saddle S M) {σ : ℝ} (hσ : σ ≠ 0)
    (h₁ : A S 1 b D L * A S 1 b D Q < 0) :
    A S σ (σ*b) (σ*D) L * A S σ (σ*b) (σ*D) Q < 0 := by
  rw [A_scale h,A_scale h,mul_mul_mul_comm,← sq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ) h₁

theorem realize_signed (h : Saddle S M) (hl : M < L) (hq : L < Q) (ht : Q < T) (hu : T < S.U)
    (h₁ : A S 1 b D M < 0) (h₂ : 0 < A S 1 b D L) (h₃ : A S 1 b D Q < 0)
    (h₄ : 0 < A S 1 b D T) {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (ref S), P p)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ y : ℝ, P ((ref S).B,(ref S).k,a*σ,y,a*σ*D) ∧
      Params.SimpleShots ((ref S).B,(ref S).k,a*σ,y,a*σ*D) 3 M := by
  have ho : ∀ i j : Fin 3, i < j → ![L,Q,T] i ≤ ![M,L,Q] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact hq.le | exact False.elim (by revert hij; decide)
  have hs (i : Fin 3) : M ≤ ![M,L,Q] i ∧ ![M,L,Q] i < ![L,Q,T] i ∧ ![L,Q,T] i < S.U ∧
      A S σ (σ*b) (σ*D) (![M,L,Q] i)*A S σ (σ*b) (σ*D) (![L,Q,T] i) < 0 := by
    fin_cases i
    · exact ⟨le_rfl,hl,hq.trans (ht.trans hu),scaled_pair h hσ (mul_neg_of_neg_of_pos h₁ h₂)⟩
    · exact ⟨hl.le,hq,ht.trans hu,scaled_pair h hσ (mul_neg_of_pos_of_neg h₂ h₃)⟩
    exact ⟨(hl.trans hq).le,ht,hu,scaled_pair h hσ (mul_neg_of_neg_of_pos h₃ h₄)⟩
  filter_upwards [resolve h ho hs hp] with a ha
  rw [mul_assoc]
  exact ha

end CrossZero.Power.Upper
