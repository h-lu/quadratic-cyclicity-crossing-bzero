module

public import CrossZero.RadiusNormal

@[expose] public section

/-! Analytic solution of the normal equations for the constrained
nearest point, with uniqueness in a fixed neighbourhood. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

abbrev Space := ℝ × Z × ℝ
def seed : Space := (0,z₀,0)
def target (β : ℝ) : Space := (β,0,0)
def Equations (β : ℝ) (z : Z) (μ : ℝ) :=
  z - z₀ = μ • grad β z ∧ psi β z = 0

def system (x : Space) : Space :=
  (x.1, x.2.1-z₀-x.2.2 • grad x.1 x.2.1, psi x.1 x.2.1)

@[simp] lemma system_seed : system seed = 0 := by simp [system,seed]

lemma system_eq (β : ℝ) (z : Z) (μ : ℝ) :
    system (β,z,μ) = target β ↔ Equations β z μ := by
  simp [system,target,Equations,sub_eq_zero]

set_option maxHeartbeats 750000 in
lemma system_smooth {j : ℕ∞ω} : ContDiff ℝ j system := by
  unfold system grad psi Z.p Z.l Z.v Z.r Z.t
  fun_prop

lemma straight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

lemma system_diff (u : Space) : fderiv ℝ system seed u =
    (u.1,u.2.1-u.2.2 • grad 0 z₀,u.2.1.v-u.1) := by
  have h := straight seed u
  have hb := firstD h
  have hz := firstD (secondD h)
  have hm := secondD (secondD h)
  have hg := ((grad_smooth (j := 1)).differentiable one_ne_zero
    (((fun t : ℝ => ((seed+t • u).1,(seed+t • u).2.1)) 0))).hasFDerivAt.comp_hasDerivAt 0
      (hb.prodMk hz)
  apply (along ((system_smooth (j := 1)).differentiable one_ne_zero seed) u).unique
  refine (hb.prodMk (((hz.sub_const z₀).sub (hm.smul hg)).prodMk (psi_deriv hb hz))).congr_deriv ?_
  simp [seed,dot,Z.p,Z.l,Z.v,Z.r,Z.t,sub_eq_add_neg,add_comm]

lemma system_kernel (u : Space) (hu : fderiv ℝ system seed u = 0) : u = 0 := by
  rw [system_diff] at hu
  rcases u with ⟨b,⟨p,l,v,r,t⟩,c⟩
  simp [Z.v] at hu
  ext <;> simp <;> grind

theorem exists_solution :
    ∃ G : Space → Space, ContDiffAt ℝ ω G 0 ∧ G 0 = seed ∧
      (∀ᶠ u in 𝓝 seed, G (system u) = u) ∧ (∀ᶠ w in 𝓝 0, system (G w) = w) :=
  inverse system_seed system_smooth.contDiffAt system_kernel

def back := Classical.choose exists_solution

lemma back_smooth : ContDiffAt ℝ ω back 0 := exists_solution.choose_spec.1
@[simp] lemma back_zero : back 0 = seed := exists_solution.choose_spec.2.1
lemma back_system : ∀ᶠ x in 𝓝 seed, back (system x) = x := exists_solution.choose_spec.2.2.1
lemma system_back : ∀ᶠ x in 𝓝 0, system (back x) = x := exists_solution.choose_spec.2.2.2

def foot (β : ℝ) := (back (target β)).2.1
def multiplier (β : ℝ) := (back (target β)).2.2

@[simp] lemma target_zero : target 0 = 0 := rfl
@[simp] lemma foot_zero : foot 0 = z₀ := by simp [foot,seed]
@[simp] lemma multiplier_zero : multiplier 0 = 0 := by simp [multiplier,seed]

lemma target_smooth {j : ℕ∞ω} : ContDiff ℝ j target := by unfold target; fun_prop
lemma foot_smooth : ContDiffAt ℝ ω foot 0 :=
  (back_smooth.comp (f := target) (0:ℝ) target_smooth.contDiffAt).snd.fst
lemma multiplier_smooth : ContDiffAt ℝ ω multiplier 0 :=
  (back_smooth.comp (f := target) (0:ℝ) target_smooth.contDiffAt).snd.snd

lemma solution : ∀ᶠ β in 𝓝 0, Equations β (foot β) (multiplier β) := by
  filter_upwards [((target_smooth (j := 1)).continuous.tendsto 0).eventually system_back] with β h
  have he : (back (target β)).1 = β := congrArg Prod.fst h
  rw [← system_eq]
  change system (β,(back (target β)).2) = _
  conv_lhs => arg 1; arg 1; rw [← he]
  exact h

lemma solution_unique : ∀ᶠ x in 𝓝 seed, Equations x.1 x.2.1 x.2.2 →
    x.2.1 = foot x.1 ∧ x.2.2 = multiplier x.1 := by
  filter_upwards [back_system] with x h he
  rw [(system_eq _ _ _).mpr he] at h
  exact ⟨congrArg (fun w : Space => w.2.1) h.symm,congrArg (fun w : Space => w.2.2) h.symm⟩

end CrossZero.Radius
