module

public import CrossZero.Centers
public import CrossZero.CommonPassage

@[expose] public section

/-! The power-law first integral with its logarithmic member at d = 0. Only
four real numbers are stored. The cutoffs l and U are for one compact
interval of regular ovals, chosen separately at each perturbation scale. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power

structure Data where
  d : ℝ
  c : ℝ
  l : ℝ
  U : ℝ

def ref (S : Data) : Params := (-S.d/2,-S.c,0,0,0)
def force (S : Data) (r : ℝ) := 1-r+S.c*r^2
def W (S : Data) (r : ℝ) := r ^ S.d
def poly (S : Data) (r : ℝ) := -1/S.d + r/(1+S.d) - S.c*r^2/(2+S.d)
def V (S : Data) (r : ℝ) :=
  if S.d = 0 then r-S.c*r^2/2-log r else W S r * poly S r
def E (S : Data) (z : Plane) := W S (q z) * (z.1^2/2) + V S (q z)

/-- Explicit inequalities on the scalar potential. No flow, existence
or regularity of any trajectory enters these inequalities. -/
def Basic (S : Data) : Prop := -1 < S.d ∧ 0 ≤ S.c ∧
  0 < S.l ∧ S.l < 1/2 ∧ ∀ r ∈ Ioo 2 S.U, force S r < 0

def Band (S : Data) (Q : ℝ) : Prop := Basic S ∧ 4 < Q ∧ Q < S.U ∧
  V S Q < V S S.l ∧ ∀ r ∈ Icc (1/2:ℝ) 4, V S r + 8*W S r < V S Q

variable {S : Data} {r Q : ℝ}

lemma Basic.dgt (h : Basic S) : -1 < S.d := h.1
lemma Basic.cnn (h : Basic S) : 0 ≤ S.c := h.2.1
lemma Basic.lp (h : Basic S) : 0 < S.l := h.2.2.1
lemma Basic.lt (h : Basic S) : S.l < 1/2 := h.2.2.2.1
lemma Basic.high (h : Basic S) (hr : 2 < r) (hu : r < S.U) : force S r < 0 :=
  h.2.2.2.2 r ⟨hr,hu⟩
lemma Basic.low (h : Basic S) (hr : r ≤ 1/2) : 0 < force S r :=
  add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg h.cnn (sq_nonneg _))
lemma Band.basic (h : Band S Q) : Basic S := h.1
lemma Band.large (h : Band S Q) : 4 < Q := h.2.1
lemma Band.upper (h : Band S Q) : Q < S.U := h.2.2.1
lemma Band.pos (h : Band S Q) : 0 < Q := by linarith [h.large]
lemma Band.floor (h : Band S Q) : V S Q < V S S.l := h.2.2.2.1
lemma Band.middle (h : Band S Q) (hl : 1/2 ≤ r) (hu : r ≤ 4) :
    V S r + 8*W S r < V S Q := h.2.2.2.2 _ ⟨hl,hu⟩

lemma W_pos (S : Data) (hr : 0 < r) : 0 < W S r := Real.rpow_pos_of_pos hr _
lemma W_deriv (S : Data) (hr : 0 < r) : HasDerivAt (W S) (S.d * (W S r/r)) r := by
  rw [W,← Real.rpow_sub_one hr.ne']
  exact Real.hasDerivAt_rpow_const (.inl hr.ne')

lemma V_cont (S : Data) (hr : 0 < r) : ContinuousAt (V S) r := by
  unfold V
  by_cases h : S.d = 0
  · simp only [h,ite_true]
    fun_prop (disch := exact hr.ne')
  simp only [ite_eq_right h]
  exact (W_deriv S hr).continuousAt.mul (show ContinuousAt (poly S) r by unfold poly; fun_prop)

lemma V_deriv (h : Basic S) (hr : 0 < r) :
    HasDerivAt (V S) (-W S r * force S r/r) r := by
  have hi := hasDerivAt_id' r
  unfold V
  by_cases ha : S.d = 0
  · simp only [ha,ite_true,W,Real.rpow_zero]
    refine ((hi.sub (((hi.pow 2).const_mul S.c).div_const 2)).sub
      (Real.hasDerivAt_log hr.ne')).congr_deriv ?_
    norm_num [force]
    field_simp
    ring
  simp only [ite_eq_right ha]
  have hp := ((hasDerivAt_const r (-1/S.d)).add (hi.div_const (1+S.d))).sub
    (((hi.pow 2).const_mul S.c).div_const (2+S.d))
  refine ((W_deriv S hr).mul hp).congr_deriv ?_
  have hb : 0 < 1+S.d := by linarith [h.dgt]
  have hc : 0 < 2+S.d := by linarith
  norm_num [force]
  field_simp
  ring

lemma V_strictMono (h : Basic S) : StrictMonoOn (V S) (Icc 2 S.U) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun r hr =>
    (V_cont S (show 0 < r by linarith [hr.1])).continuousWithinAt) ?_
  intro r hr
  rw [interior_Icc] at hr
  have hp : 0 < r := by linarith [hr.1]
  rw [(V_deriv h hp).deriv]
  exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (W_pos S hp)) (h.high hr.1 hr.2)) hp

lemma below_antitone (h : Basic S) : StrictAntiOn (V S) (Ioc 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun r hr => (V_cont S hr.1).continuousWithinAt
  intro r hr
  have hr' : r ∈ Ioc (0:ℝ) (1/2) := interior_subset hr
  rw [(V_deriv h hr'.1).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (W_pos S hr'.1))
    (h.low hr'.2)) hr'.1

lemma ref_eval (S : Data) (z : Plane) : (ref S).field.eval z =
    (force S (q z) - S.d/2*z.1^2,z.1*q z) := by
  simp [Params.field,ref,Params.k,Params.B,Params.b,Params.α,Params.δ,Y_eval,force]
  ring

@[simp] lemma E_turn (S : Data) (Q : ℝ) : E S (upperTurn 0 Q) = V S Q := by
  rw [E,q_upperTurn]
  simp [upperTurn]

lemma E_deriv (h : Basic S) {σ : ℝ} {γ : ℝ → Plane} {t : ℝ}
    (hd : HasDerivAt γ ((σ • (ref S).field).eval (γ t)) t) (hq : 0 < q (γ t)) :
    HasDerivAt (E S ∘ γ) 0 t := by
  have hx := deriv_x hd
  have hr : HasDerivAt (fun u => q (γ u)) ((σ • (ref S).field).eval (γ t)).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_add 1
  rw [QuadField.eval_smul,ref_eval] at hx hr
  refine ((((W_deriv S hq).comp t hr).mul ((hx.pow 2).div_const 2)).add
    ((V_deriv h hq).comp t hr)).congr_deriv ?_
  norm_num [Prod.smul_fst,Prod.smul_snd]
  field_simp
  ring

end CrossZero.Power
