module

public import CrossZero.SmoothShot

@[expose] public section

/-! Orientation, the logarithmic derivative, and the differentiated
shooting identity (2.13). -/

noncomputable section
open Set Filter Topology
namespace CrossZero.Params

variable {p : Params} {σ Q d : ℝ}

lemma transShot.endpoint (h : p.transShot σ Q) :
    (p.shot σ Q).2 = (0,p.arrival σ Q - 1) :=
  congrArg Prod.snd h.hits.eq_hit

/-- The exact signed transport formula on either side. -/
theorem transShot.variation (h : p.transShot σ Q) :
    ∃ γ, Segment (σ • p.field) γ (p.shot σ Q).1 ∧ γ 0 = upperTurn p.δ Q ∧
      γ (p.shot σ Q).1 = (p.shot σ Q).2 ∧
      (∀ t ∈ Ioo 0 (p.shot σ Q).1, ¬Bottom (γ t)) ∧
      (p.field.eval (p.shot σ Q).2).1 * deriv (p.arrival σ) Q =
        Real.exp (∫ t in (0:ℝ)..(p.shot σ Q).1, (σ • p.field).div (γ t)) * p.Gq Q := by
  have hx := upperTurn_deriv p.δ h.1
  have hy := (h.smooth_at.1.differentiableAt (by simp)).hasDerivAt
  have ht := (h.smooth_at.2.differentiableAt (by simp)).hasDerivAt
  obtain ⟨γ,hd,hz,hw,hn,he⟩ := FirstHit.det h.local_hits hx
    ((hasDerivAt_const Q (0:ℝ)).prodMk (hy.sub_const 1)) ht
  refine ⟨γ,hd,hz,hw.trans h.endpoint.symm,hn,?_⟩
  apply mul_left_cancel₀ h.2.1
  rw [h.endpoint]
  rw [QuadField.eval_smul,QuadField.eval_smul,p.eval_turn h.1] at he
  simp only [det2_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_zero,zero_mul,mul_one,sub_zero] at he
  linear_combination he

theorem transShot.negative (h : p.transShot σ Q) (hr : p.regular Q) :
    deriv (p.arrival σ) Q < 0 := by
  obtain ⟨γ,_,_,_,_,he⟩ := h.variation
  have hn := he.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hr.2)
  exact neg_of_mul_neg_right hn h.2.2.2.le

def openTurn (p : Params) (Q : ℝ) : Prop :=
  p.regular Q ∧ p.transShot 1 Q ∧ p.transShot (-1) Q

theorem high_open :
    ∀ᶠ p : Params in 𝓝 0, ∀ Q : ℝ, 64 < Q → p.root Q → p.openTurn Q := by
  filter_upwards [high_transverse] with p hp Q hQ hr
  exact ⟨hr.1,hp Q hQ hr⟩

lemma openTurn.passes (h : p.openTurn Q) : p.passes Q := by
  exact ⟨by simpa using h.2.1.2.2.1.reaches,h.2.2.2.2.1.reaches⟩

lemma openTurn.slopes (h : p.openTurn Q) : deriv p.FL Q < 0 ∧ deriv p.FR Q < 0 :=
  ⟨h.2.1.negative h.1,h.2.2.negative h.1⟩

lemma openTurn.f_smooth (h : p.openTurn Q) :
    ContDiffAt ℝ (⊤ : ℕ∞) p.f Q :=
  h.2.1.smooth_at.1.sub h.2.2.smooth_at.1

lemma openTurn.f_joint_smooth (h : p.openTurn Q) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Params × ℝ => v.1.f v.2) (p,Q) :=
  h.2.1.arrival_smooth.sub h.2.2.arrival_smooth

lemma openTurn.exp_test (h : p.openTurn Q) (hd : d ≠ 0) :
    Real.exp (p.D d Q / d) = deriv p.FL Q / deriv p.FR Q := by
  rw [D,mul_div_cancel_left₀ _ hd]
  exact Real.exp_log (div_pos_of_neg_of_neg h.slopes.1 h.slopes.2)

theorem openTurn.f_deriv (h : p.openTurn Q) (hd : d ≠ 0) :
    HasDerivAt p.f (deriv p.FR Q * (Real.exp (p.D d Q / d) - 1)) Q := by
  have hl : HasDerivAt p.FL (deriv p.FL Q) Q :=
    (h.2.1.smooth_at.1.differentiableAt (by simp)).hasDerivAt
  have hr : HasDerivAt p.FR (deriv p.FR Q) Q :=
    (h.2.2.smooth_at.1.differentiableAt (by simp)).hasDerivAt
  refine (hl.sub hr).congr_deriv ?_
  rw [h.exp_test hd,mul_sub,mul_div_cancel₀ _ h.slopes.2.ne,mul_one]

theorem openTurn.critical_iff (h : p.openTurn Q) (hd : d ≠ 0) :
    deriv p.f Q = 0 ↔ p.D d Q = 0 := by
  rw [(h.f_deriv hd).deriv,mul_eq_zero,or_iff_right h.slopes.2.ne,sub_eq_zero,
    Real.exp_eq_one_iff,div_eq_zero_iff,or_iff_left hd]

end CrossZero.Params
