module

public import CrossZero.RadiusCritical

@[expose] public section

attribute [local instance 2000] CrossZero.q₀._proof_1

/-! A smooth defining function on all twelve coefficients.  The scaling
factor is chosen so that the restriction is exactly the polynomial Ψ. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

abbrev Z := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Z.p (z : Z) := z.1
abbrev Z.l (z : Z) := z.2.1
abbrev Z.v (z : Z) := z.2.2.1
abbrev Z.r (z : Z) := z.2.2.2.1
abbrev Z.t (z : Z) := z.2.2.2.2

def z₀ : Z := (0,-1,0,1,1)

def sym (β : ℝ) (z : Z) : QuadField :=
  ⟨z.p,0,z.l,-β,0,z.v,0,z.r,0,0,z.t,0⟩

def project (X : QuadField) : Z := (X.p00,X.p01,X.p02,X.q10,X.q11)

@[simp] lemma sym_base (β : ℝ) : sym β z₀ = X_B (-β) := rfl
@[simp] lemma sym_zero : sym 0 z₀ = X_B 0 := by rw [sym_base,neg_zero]
@[simp] lemma project_sym (β : ℝ) (z : Z) : project (sym β z) = z := rfl
@[simp] lemma reflect_sym (β : ℝ) (z : Z) : reflect (sym β z) = sym β z := by simp [reflect,sym]

lemma sym_smooth {j : ℕ∞ω} : ContDiff ℝ j (fun x : ℝ × Z => sym x.1 x.2) := by
  rw [QuadField.contDiff_iff]
  simp only [sym, Z.p, Z.l, Z.v, Z.r, Z.t]
  repeat' apply And.intro
  all_goals fun_prop

lemma sym_limit : Tendsto (fun x : ℝ × Z => sym x.1 x.2) (𝓝 (0,z₀)) (𝓝 (X_B 0)) := by
  simpa using (sym_smooth (j := 1)).continuous.tendsto (0,z₀)

def psi (β : ℝ) (z : Z) : ℝ :=
  z.v * (z.p*z.t^2 - z.l*z.r*z.t + z.v*z.r^2) - β*(z.t+β)*(z.l^2-4*z.p*z.v)

def C (z : Z) := z.p-z.l*z.r/z.t+z.v*(z.r/z.t)^2
def L (z : Z) := z.l-2*z.v*z.r/z.t

@[simp] lemma C_zero : C z₀ = 1 := by norm_num [C,z₀,Z.p,Z.l,Z.v,Z.r,Z.t]
@[simp] lemma L_zero : L z₀ = -1 := by norm_num [L,z₀,Z.l,Z.v,Z.r,Z.t]

def factor (X : QuadField) : ℝ :=
  (X.q11-2*X.p20)*(X.p01-2*X.p02*X.q10/X.q11)

def sep (X : QuadField) : ℝ :=
  (factor X)^2 * (crit (normal X).B - (normal X).k)

lemma factor_smooth : ContDiffAt ℝ ω factor (X_B 0) := by
  unfold factor
  fun_prop (disch := simp [X_B])

lemma sep_smooth : ContDiffAt ℝ ω sep (X_B 0) := by
  have h : ContDiffAt ℝ ω normal (X_B 0) := contDiff_par.contDiffAt.comp _ chart_smooth
  have hc : ContDiffAt ℝ ω crit (normal (X_B 0)).B := by
    simpa [Params.B] using crit_smooth
  exact (factor_smooth.pow 2).mul ((hc.comp (f := fun X => (normal X).B) _ h.fst).sub h.snd.fst)

lemma sep_reflect : ∀ᶠ X in 𝓝 (X_B 0), sep (reflect X) = sep X := by
  filter_upwards [chart_reflect] with X h
  unfold sep normal
  rw [h]
  rfl

lemma necessary : ∃ r > 0, ∀ᶠ X in 𝓝 (X_B 0), ∀ ρ ≤ r,
    N X H ρ ≤ 3 ∧ (3 ≤ N X H ρ → 0 < sep X) := by
  obtain ⟨r,hr,he⟩ := projection_transport
  have hc : factor (X_B 0) ≠ 0 := by norm_num [factor,X_B]
  refine ⟨r,hr,?_⟩
  filter_upwards [he,normal_tendsto.eventually n_three,
    factor_smooth.continuousAt.eventually_ne hc] with X hx hn hf ρ hρ
  have hb := (N_mono_radius hρ).trans hx
  refine ⟨hb.trans ?_,fun h => mul_pos (sq_pos_of_ne_zero hf) (sub_pos.mpr (hn ?_))⟩
  · exact_mod_cast bound_le_three (normal X).B (normal X).k (normal X).α
  · exact_mod_cast h.trans hb

end CrossZero.Radius
