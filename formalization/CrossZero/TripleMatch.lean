module

public import CrossZero.TripleTests

@[expose] public section

/-! A terminal strict sign, matched through a drift which is common
to four test heights of one field. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Power.Upper

variable {S : Data} {M L R Q D D' b : ℝ}

lemma first_cont (h : Saddle S M) (b Q : ℝ) : Continuous (fun D => A S 1 b D Q) := by
  simp_rw [A_first h]
  fun_prop

lemma first_anti (h : Saddle S M) (hl : M ≤ Q) (hu : Q ≤ S.U)
    (he : D' < D) (b : ℝ) : A S 1 b D Q < A S 1 b D' Q := by
  rw [A_first h,A_first h]
  have hi : 0 < inverse S Q := moment_pos h hl hu inv_cont fun _ hr => one_div_pos.mpr hr
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right he (mul_pos (sub_pos.mpr h.slope) hi)) _

lemma matched_first (h : Saddle S M) (hl : M ≤ L) (hr : L < R) (hu : R < S.U)
    (hp : 0 < D) (hd : D ≤ 1) (hb : -2 ≤ b) (hn : A S 1 b D R < 0)
    (h₀ : 0 < A S 1 b 0 S.U) :
    ∃ E ∈ Ioc 0 D, ∃ Q ∈ Ioo L S.U, A S 1 b E Q < 0 ∧ 0 < A S 1 b E S.U := by
  by_cases hh : 0 < A S 1 b D S.U
  · exact ⟨D,⟨hp,le_rfl⟩,R,⟨hr,hu⟩,hn,hh⟩
  obtain ⟨E,⟨he,he'⟩,hz⟩ := intermediate_value_Icc' hp.le (first_cont h b S.U).continuousOn
    (show (0:ℝ) ∈ Icc (A S 1 b D S.U) (A S 1 b 0 S.U) from ⟨le_of_not_gt hh,h₀.le⟩)
  change A S 1 b E S.U = 0 at hz
  have he₀ : 0 < E := he.lt_of_ne (by intro e; rw [← e] at hz; exact h₀.ne' hz)
  have hdamp : 0 < damp S 1 b E S.U := by
    rw [damp,one_mul,sub_pos,div_lt_iff₀ h.pos]
    have hc' := mul_le_of_le_one_right (sub_pos.mpr h.slope).le (he'.trans hd)
    have hh' : 2 < b+S.U := by linarith [h.low,h.high]
    nlinarith [h.basic.dgt,h.low,h.high,mul_lt_mul_of_pos_right hh' h.pos]
  obtain ⟨Q,hQ,hq⟩ := moment_drop h (hl.trans hr.le) hu (damp_cont S 1 b E) hdamp
  change A S 1 b E Q < A S 1 b E S.U at hq
  rw [hz] at hq
  obtain ⟨u,hu',hq'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT he₀)).and
    (((first_cont h b Q).continuousAt.eventually (gt_mem_nhds hq)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,⟨hu'.1,hu'.2.le.trans he'⟩,Q,⟨hr.trans hQ.1,hQ.2⟩,hq',
    hz.symm.trans_lt (first_anti h h.high.le le_rfl hu'.2 b)⟩

theorem alternating (h : Saddle S M) (hl : M < L) (hr : L < R) (hu : R < S.U)
    (hp : 0 < D) (hd : D ≤ 1) (hb : -2 ≤ b) (h₁ : A S 1 b 0 M < 0)
    (h₂ : 0 < A S 1 b D L) (h₃ : A S 1 b D R < 0) (h₄ : 0 < A S 1 b 0 S.U) :
    ∃ E Q T : ℝ, 0 < E ∧ L < Q ∧ Q < T ∧ T < S.U ∧
      A S 1 b E M < 0 ∧ 0 < A S 1 b E L ∧ A S 1 b E Q < 0 ∧ 0 < A S 1 b E T := by
  obtain ⟨E,he,Q,hQ,hq,hs⟩ := matched_first h hl.le hr hu hp hd hb h₃ h₄
  have hc : ContinuousAt (A S 1 b E) S.U :=
    (moment_continuous h.basic.lp h.span (damp_cont S 1 b E)).continuousAt.comp (V_cont _ h.pos)
  obtain ⟨T,hT,ht⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hQ.2)).and
    ((hc.eventually (lt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨E,Q,T,he.1,hQ.1,hT.1,hT.2,
    (first_anti h le_rfl h.high.le he.1 b).trans h₁,?_,hq,ht⟩
  rcases he.2.eq_or_lt with rfl|hh
  · exact h₂
  exact h₂.trans (first_anti h hl.le (hr.trans hu).le hh b)

lemma dir_bound (K D : ℝ) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, -2 ≤ dir x.1 x.2 K ∧ Mixed.gap x.1 x.2 * D ≤ 1 := by
  have hg : ContinuousAt (fun x : ℝ × ℝ => Mixed.gain x.2) 0 :=
    Mixed.gain_smooth.continuousAt.comp (x := (0:ℝ × ℝ)) (f := fun x : ℝ × ℝ => x.2)
      continuousAt_snd
  have hc : ContinuousAt (fun x : ℝ × ℝ => Mixed.gap x.1 x.2) 0 := by unfold Mixed.gap; fun_prop
  have hd : ContinuousAt (fun x : ℝ × ℝ => dir x.1 x.2 K) 0 := by
    unfold dir q₀
    fun_prop (disch := norm_num)
  have h₁ : -2 < dir (0:ℝ) 0 K := by norm_num [dir,Mixed.gap,q₀]
  have h₂ : Mixed.gap (0:ℝ) 0 * D < 1 := by norm_num [Mixed.gap]
  filter_upwards [hd.eventually (lt_mem_nhds h₁),(hc.mul_const D).eventually
    (gt_mem_nhds h₂)] with x h₁' h₂'
  exact ⟨le_of_lt h₁',le_of_lt h₂'⟩

end CrossZero.Power.Upper
