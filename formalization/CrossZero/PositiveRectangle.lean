module

public import CrossZero.SphericalCriterion

@[expose] public section

/-! A fixed positive slice. Every prescribed central rectangle lies
strictly below all sufficiently high reference energies. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

variable {t S Q R : ℝ} {z : Plane}

def Below (t S Q R : ℝ) : Prop :=
  ∀ z : Plane, |z.1| ≤ R → q z ∈ Icc (1/R) R → E (data t S) z < pot t S Q

lemma E_eq (h : small t) (S : ℝ) (z : Plane) :
    E (data t S) z = Z t (q z) * (z.1^2/2 + shape t S (q z)) := by
  rw [mul_add,← pot_eq h]
  rfl

lemma E_cont (t S : ℝ) (hz : 0 < q z) : ContinuousAt (E (data t S)) z :=
  (((W_deriv (data t S) hz).continuousAt.comp continuous_q.continuousAt).mul
    (show ContinuousAt (fun z : Plane => z.1^2/2) z by fun_prop)).add
    ((V_cont (data t S) hz).comp continuous_q.continuousAt)

lemma E_ge (t S : ℝ) (hz : 0 < q z) : pot t S (q z) ≤ E (data t S) z :=
  le_add_of_nonneg_left (mul_nonneg (Z_pos t hz).le (by positivity))

lemma below_eventually (h : small t) (hR : 2 ≤ R) :
    ∃ M : ℝ, Large t M ∧ ∀ Q ≥ M, ∀ S > Q, Below t S Q R := by
  let A := Z t (1/R)*(R^2/2+1/t+2*R)
  have hp : 0 < R := by linarith
  have ht := h.1
  have hb : 0 < A := mul_pos (Z_pos t (by positivity)) (by positivity)
  obtain ⟨M,hm⟩ := exists_gt (max ((128/t)^2) ((3*A)^2))
  have hl : Large t M := (le_max_left _ _).trans hm.le
  refine ⟨M,hl,?_⟩
  intro Q hQ S hS z hx hz
  have hq := hl.mono hQ
  have hs := (hq.one h).trans hS
  have he : 3*A < √Q := (Real.lt_sqrt (by positivity)).mpr
    (((le_max_right _ _).trans_lt hm).trans_le hQ)
  have hr := (one_div_pos.mpr hp).trans_le hz.1
  have hx' : z.1^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg z.1) hx 2
  have ha : E (data t S) z ≤ A := by
    rw [E_eq h]
    exact (mul_le_mul_of_nonneg_left
      (show z.1^2/2+shape t S (q z) ≤ R^2/2+1/t+2*R by
        linarith [shape_upper h hs hr,hz.2]) (Z_pos t hr).le).trans
      (mul_le_mul_of_nonneg_right (Z_anti h (one_div_pos.mpr hp) hz.1) (by positivity))
  linarith [scale_ge h (hq.one h).le,pot_lower h hs (hq.pos h) hS.le]

lemma below_floor (h : small t) (hq : Large t Q) (hu : Q < S)
    (hR : 2 ≤ R) (hb : Below t S Q R) : floorQ t S < 1/R := by
  by_contra! hn
  let z := upperTurn 0 (floorQ t S)
  have hx : |z.1| ≤ R := by simp [z,upperTurn]; linarith
  have hz : q z ∈ Icc (1/R) R := by
    rw [show q z = floorQ t S from q_upperTurn _ _]
    exact ⟨hn,by linarith [floor_lt h (hq.mono hu.le)]⟩
  have he := hb _ hx hz
  rw [show E (data t S) z = _ from E_turn _ _] at he
  exact (band h hq hu).floor.not_ge he.le

lemma bottom (h : small t) (hq : Large t Q) (hu : Q < S)
    (hR : 2 ≤ R) (hb : Below t S Q R) (x : ℝ) (hx : |x| ≤ R) :
    ∃ z ∈ level (data t S) Q, z.1 = x ∧ 0 < q z ∧ q z ≤ 1/R := by
  let f := fun r : ℝ => (x,r-1)
  have hf (r) : q (f r) = r := by simp [f,q]
  have hl := below_floor h hq hu hR hb
  have hp := floor_pos t ((hq.mono hu.le).pos h)
  have h₁ : 1/R ≤ 1 := (div_le_iff₀ (by linarith : 0 < R)).mpr (by linarith)
  have hs := (hq.one h).trans hu
  have hc : ContinuousOn (E (data t S) ∘ f) (Icc (floorQ t S) (1/R)) := by
    intro r hr
    exact ((E_cont t S (z := f r) (by rw [hf]; exact hp.trans_le hr.1)).comp
      (show ContinuousAt f r by unfold f; fun_prop)).continuousWithinAt
  have he : pot t S Q < E (data t S) (f (floorQ t S)) := by
    refine lt_of_lt_of_le ?_ (E_ge _ _ (by rw [hf]; exact hp))
    rw [hf]
    exact (band h hq hu).floor
  have he' := hb (f (1/R)) hx (by rw [hf]; exact ⟨le_rfl,by linarith⟩)
  obtain ⟨r,hr,hf'⟩ := intermediate_value_Icc' hl.le hc
    (show pot t S Q ∈ Icc _ _ from ⟨he'.le,he.le⟩)
  exact ⟨f r,⟨show q (f r) ∈ Icc (floorQ t S) S by rw [hf]; exact ⟨hr.1,by linarith [hr.2]⟩,
    hf'⟩,rfl,by rw [hf]; exact hp.trans_le hr.1,by rw [hf]; exact hr.2⟩

end CrossZero.Power.Positive
