module

public import CrossZero.Centers
public import CrossZero.CommonPassage

@[expose] public section

/-! A reversible reference family for the fixed B=0 lower bound.
The free parameter S is the actual upper saddle height. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

def c (S : ℝ) := (S-1)/S^2
def ref (S : ℝ) : Params := (0,-c S,0,0,0)
def force (S r : ℝ) := 1-r+c S*r^2
def V (S r : ℝ) := r - c S*r^2/2 - log r
def E (S : ℝ) (z : Plane) := z.1^2/2 + V S (q z)
def floorQ (S : ℝ) := exp (-(S+1))

variable {S Q r : ℝ}

lemma c_pos (hS : 1 < S) : 0 < c S := by
  have : 0 < S := by linarith
  unfold c
  exact div_pos (sub_pos.mpr hS) (sq_pos_of_pos this)

lemma c_mul (hS : 1 < S) : c S * S < 1 := by
  have hn : 0 < S := by linarith
  unfold c
  field_simp
  linarith

lemma force_factor (hS : 0 < S) (r : ℝ) :
    force S r = (1-r/S)*(1-r+r/S) := by
  unfold force c
  field_simp
  ring

lemma high_force (h : 2 < r) (hr : r < S) : force S r < 0 := by
  have hS : 0 < S := by linarith
  have hh := (div_lt_one hS).mpr hr
  rw [force_factor hS]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

lemma low_force (hS : 1 < S) (h : r ≤ 1/2) : 0 < force S r := by
  exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (c_pos hS).le (sq_nonneg _))

lemma V_deriv (S : ℝ) (hr : 0 < r) : HasDerivAt (V S) (-force S r/r) r := by
  have h := hasDerivAt_id' r
  have hv := (h.sub (((h.pow 2).const_mul (c S)).div_const 2)).sub (Real.hasDerivAt_log hr.ne')
  refine hv.congr_deriv ?_
  norm_num [force]
  field_simp
  ring

lemma V_strictMono (S : ℝ) : StrictMonoOn (V S) (Icc 2 S) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun r hr =>
    (V_deriv S (show 0 < r by linarith [hr.1])).continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [interior_Icc] at hr
  have h : 0 < r := by linarith [hr.1]
  rw [(V_deriv S h).deriv]
  exact div_pos (neg_pos.mpr (high_force hr.1 hr.2)) h

lemma V_lower (hS : 1 < S) (hr : 0 ≤ r) (hu : r ≤ S) :
    r/2 - log r ≤ V S r := by
  have h := (mul_le_mul_of_nonneg_left hu (c_pos hS).le).trans (c_mul hS).le
  unfold V
  nlinarith [mul_le_mul_of_nonneg_right h hr]

lemma V_upper (hS : 1 < S) (r : ℝ) : V S r ≤ r - log r := by
  unfold V
  linarith [mul_nonneg (c_pos hS).le (sq_nonneg r)]

lemma V_middle (hS : 1 < S) (hl : 1/2 ≤ r) (hu : r ≤ 4) : V S r ≤ 5 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have he := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hl
  rw [one_div,Real.log_inv] at he
  linarith [V_upper hS r]

lemma V_high (hQ : 64 ≤ Q) (hu : Q ≤ S) : 25 < V S Q := by
  have hs : 1 < S := by linarith
  have h := V_lower hs (show (0:ℝ) ≤ 64 by norm_num) (by linarith)
  have hl : log 64 ≤ 6 := by
    rw [show (64:ℝ) = 2^6 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (show 25 < V S 64 by linarith).trans_le ((V_strictMono S).monotoneOn
    ⟨by norm_num,by linarith⟩ ⟨by linarith,hu⟩ hQ)

lemma V_high_upper (hQ : 64 ≤ Q) (hu : Q ≤ S) : V S Q ≤ S :=
  (V_upper (show 1 < S by linarith) _).trans ((sub_le_self _
    (log_nonneg (show 1 ≤ Q by linarith))).trans hu)

lemma floor_lt (hS : 1 < S) : floorQ S < 1/2 := by
  rw [floorQ,Real.exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp (S+1)])

lemma V_floor (hS : 1 < S) : S < V S (floorQ S) := by
  have hl : 0 < floorQ S := exp_pos _
  have h := V_lower hS hl.le (show floorQ S ≤ S by linarith [floor_lt hS])
  rw [show log (floorQ S) = -(S+1) from Real.log_exp _] at h
  linarith

lemma ref_eval (S : ℝ) (z : Plane) : (ref S).field.eval z = (force S (q z),z.1*q z) := by
  simp [Params.field,ref,Params.k,Params.B,Params.b,Params.α,Params.δ,Y_eval,force]

@[simp] lemma E_turn (S Q : ℝ) : E S (upperTurn 0 Q) = V S Q := by
  rw [E,q_upperTurn]
  simp [upperTurn]

lemma E_deriv {σ : ℝ} {γ : ℝ → Plane} {t : ℝ}
    (hd : HasDerivAt γ ((σ • (ref S).field).eval (γ t)) t) (hq : 0 < q (γ t)) :
    HasDerivAt (E S ∘ γ) 0 t := by
  have hx := deriv_x hd
  have hr : HasDerivAt (fun u => q (γ u)) ((σ • (ref S).field).eval (γ t)).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_add 1
  rw [QuadField.eval_smul,ref_eval] at hx hr
  refine ((((hx.pow 2).div_const 2).add ((V_deriv S hq).comp t hr))).congr_deriv ?_
  norm_num [Prod.smul_fst,Prod.smul_snd]
  field_simp
  ring

end CrossZero.Melnikov
