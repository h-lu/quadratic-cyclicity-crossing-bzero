module

public import CrossZero.Velocity

@[expose] public section

/-! Returning to the true normal coordinate. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : ℕ} {K : Set E} {R : P × E × ℝ → ℝ × ℝ}
  {Z : E → E} {φ : E × ℝ → E} {a w : ℝ} {y : E} {p : P}
  {u : (P × ℝ) × E × ℝ → ℝ × ℝ}

def rescaled (a : ℝ) (x : P × E × ℝ) : (P × ℝ) × E × ℝ :=
  ((x.1,a),x.2.1,a⁻¹*x.2.2)

def adjust (a : ℝ) (u : (P × ℝ) × E × ℝ → ℝ × ℝ) (x : P × E × ℝ) : ℝ × ℝ :=
  (a⁻¹*x.2.2) • u (rescaled a x)

def project (φ : E × ℝ → E) (A : P × E × ℝ → ℝ × ℝ) (x : P × E × ℝ) : E :=
  φ (x.2.1,(A x).1)

def correction (R : P × E × ℝ → ℝ × ℝ) (φ : E × ℝ → E) (A : P × E × ℝ → ℝ × ℝ)
    (x : P × E × ℝ) : ℝ × ℝ :=
  let r := R x
  let s := R (x.1,project φ A x,0)
  (s.1-r.1,r.2-s.2)

lemma jet_scale (a : ℝ) (x : P × E × ℝ) (R : P × E × ℝ → ℝ × ℝ) (Z : E → E) :
    Jet (fun z : P × E × ℝ => a⁻¹*z.2.2) x (velocity R Z x) (-(R x).2*(a⁻¹*x.2.2)) := by
  refine (((Jet.identity x (velocity R Z x)).snd.snd).scalar a⁻¹).change ?_
  dsimp [velocity]
  ring

lemma jet_rescale (a : ℝ) (x : P × E × ℝ) (R : P × E × ℝ → ℝ × ℝ) (Z : E → E) :
    Jet (rescaled a) x (velocity R Z x) (0,(R x).1 • Z x.2.1,-(R x).2*(a⁻¹*x.2.2)) := by
  have h := Jet.identity x (velocity R Z x)
  exact (h.fst.prod (Jet.const _ _ a)).prod (h.snd.fst.prod (jet_scale _ _ _ _))

lemma jet_adjust (ha : a ≠ 0) (hu : Differentiable ℝ u) (hφ : φ (y,0) = y)
    (h : sectionTangent (transport R Z φ) u (p,a) (y,a⁻¹*w)) :
    Jet (adjust a u) (p,y,w) (velocity R Z (p,y,w)) (correction R φ (adjust a u) (p,y,w)) := by
  let x := (p,y,w)
  let q : Lift P E := ((p,a),(y,a⁻¹*w),u (rescaled a x))
  have he : raw (pack q) = x := by simp [q,pack,raw,x,mul_inv_cancel_left₀ ha]
  have hd : Jet u (rescaled a x)
      (0,(R x).1 • Z y,-(R x).2*(a⁻¹*w))
      ((R x).2 • u (rescaled a x)+quotient R φ (pack q)) := by
    constructor
    · exact hu _
    · change fderiv ℝ u (rescaled a x) (0,(transport R Z φ q).1) =
        (transport R Z φ q).2 at h
      dsimp only [transport] at h
      rw [he] at h
      exact h
  have hj := hd.comp (jet_rescale a x R Z)
  refine ((jet_scale a x R Z).smul hj).change ?_
  have hm : (a⁻¹*w) • quotient R φ (pack q) = jump R φ (pack q) :=
    quotient_mul R φ (pack q) hφ
  have he' : moved φ (pack q) = (p,project φ (adjust a u) x,0) := rfl
  change (a⁻¹*w) • ((R x).2 • u (rescaled a x)+quotient R φ (pack q)) +
    (-(R x).2*(a⁻¹*w)) • u (rescaled a x) = correction R φ (adjust a u) x
  rw [smul_add,hm,smul_smul,mul_comm _ (R x).2,neg_mul,neg_smul,add_right_comm,
    add_neg_cancel,zero_add]
  dsimp only [jump]
  rw [he,he']
  rfl

structure Shift (R : P × E × ℝ → ℝ × ℝ) (Z : E → E) (φ : E × ℝ → E)
    (K : Set E) (n : ℕ) (A : P × E × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ n A
  on_base : ∀ p y, A (p,y,0) = 0
  law : ∀ᶠ q : P × ℝ in 𝓝 0, ∀ y ∈ K, Jet A (q.1,y,q.2) (velocity R Z (q.1,y,q.2))
    (correction R φ A (q.1,y,q.2))

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

theorem Rates.shift (h : Rates R Z φ K (n+2)) (hk : IsCompact K) :
    ∃ A, Shift R Z φ K (n+1) A := by
  obtain ⟨ε,_,u,hu⟩ := h.solve hk
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hu.law
  let a := r/2
  have ha := half_pos hr
  have hd : ContDiff ℝ (n+1:ℕ) (adjust a u) :=
    (show ContDiff ℝ (n+1:ℕ) (fun x : P × E × ℝ => a⁻¹*x.2.2) by fun_prop).smul
      (hu.smooth.comp (f := rescaled a) (by unfold rescaled; fun_prop))
  refine ⟨adjust a u,hd,fun p y => by simp [adjust],?_⟩
  filter_upwards [ball_mem_nhds (0:P × ℝ) ha] with q hq y hy
  rw [mem_ball,dist_zero_right] at hq
  have hm : dist (q.1,a) (0:P × ℝ) < r := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ha.le]
    exact max_lt ((norm_fst_le q).trans_lt (hq.trans (half_lt_self hr))) (half_lt_self hr)
  have hw : a⁻¹*q.2 ∈ closedBall (0:ℝ) 1 := by
    rw [mem_closedBall_zero_iff,norm_mul,norm_inv,Real.norm_of_nonneg ha.le]
    exact (inv_mul_le_iff₀ ha).mpr (by rw [mul_one]; exact (norm_snd_le q).trans hq.le)
  exact jet_adjust ha.ne' (hu.smooth.differentiable (by simp)) (h.fixed y hy) (hh hm _ ⟨hy,hw⟩).1

end CrossZero.Fiber
