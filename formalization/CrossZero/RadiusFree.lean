module

public import CrossZero.RadiusStationary

@[expose] public section

/-! The unrestricted projection adds the normal equation in the
coefficient -β.  Solving the coupled system also gives an analytic
inverse for the scalar radius equation. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def parameter (x : Space) := x.1 - x.2.2 * partialBeta x.1 x.2.1

def full (x : Space) : Space := (parameter x,(system x).2)

@[simp] lemma full_seed : full seed = 0 := by
  simp [full,show parameter seed = 0 by simp [parameter,seed]]

lemma parameter_smooth {j : ℕ∞ω} : ContDiff ℝ j parameter := by
  unfold parameter partialBeta Z.p Z.l Z.v Z.t
  fun_prop

lemma full_smooth {j : ℕ∞ω} : ContDiff ℝ j full :=
  parameter_smooth.prodMk system_smooth.snd

lemma parameter_diff (u : Space) : fderiv ℝ parameter seed u = u.1+u.2.2 := by
  have h := straight seed u
  have hb := firstD h
  have hz := firstD (secondD h)
  have hm := secondD (secondD h)
  have hg := ((partial_smooth (j := 1)).differentiable one_ne_zero
    (((fun t : ℝ => ((seed+t • u).1,(seed+t • u).2.1)) 0))).hasFDerivAt.comp_hasDerivAt 0
      (hb.prodMk hz)
  apply (along ((parameter_smooth (j := 1)).differentiable one_ne_zero seed) u).unique
  refine (hb.sub (hm.mul hg)).congr_deriv ?_
  simp [seed]

lemma full_diff (u : Space) : fderiv ℝ full seed u =
    (u.1+u.2.2,u.2.1-u.2.2 • grad 0 z₀,u.2.1.v-u.1) := by
  have h := along ((system_smooth (j := 1)).differentiable one_ne_zero seed) u
  have hp := along ((parameter_smooth (j := 1)).differentiable one_ne_zero seed) u
  rw [system_diff] at h
  rw [parameter_diff] at hp
  exact (along ((full_smooth (j := 1)).differentiable one_ne_zero seed) u).unique
    (hp.prodMk (secondD h))

lemma full_kernel (u : Space) (hu : fderiv ℝ full seed u = 0) : u = 0 := by
  rw [full_diff] at hu
  rcases u with ⟨b,⟨p,l,v,r,t⟩,c⟩
  simp [Z.v] at hu
  ext <;> simp <;> grind

theorem exists_full :
    ∃ G : Space → Space, ContDiffAt ℝ ω G 0 ∧ G 0 = seed ∧
      (∀ᶠ u in 𝓝 seed, G (full u) = u) ∧ (∀ᶠ w in 𝓝 0, full (G w) = w) :=
  inverse full_seed full_smooth.contDiffAt full_kernel

def free := Classical.choose exists_full
lemma free_smooth : ContDiffAt ℝ ω free 0 := exists_full.choose_spec.1
@[simp] lemma free_zero : free 0 = seed := exists_full.choose_spec.2.1
lemma free_full : ∀ᶠ x in 𝓝 seed, free (full x) = x := exists_full.choose_spec.2.2.1
lemma full_free : ∀ᶠ x in 𝓝 0, full (free x) = x := exists_full.choose_spec.2.2.2

def root (D : ℝ) := (free (target D)).1

@[simp] lemma root_zero : root 0 = 0 := by simp [root,seed]
lemma root_smooth : ContDiffAt ℝ ω root 0 :=
  (free_smooth.comp (f := target) (0:ℝ) target_smooth.contDiffAt).fst

def locus (β : ℝ) : Space := (β,foot β,multiplier β)
@[simp] lemma locus_zero : locus 0 = seed := by simp [locus,seed]

lemma locus_smooth : ContDiffAt ℝ ω locus 0 :=
  contDiffAt_id.prodMk (foot_smooth.prodMk multiplier_smooth)

lemma locus_limit : Tendsto locus (𝓝 0) (𝓝 seed) := by
  simpa using locus_smooth.continuousAt.tendsto

lemma back_target : ∀ᶠ β in 𝓝 0, back (target β) = locus β := by
  filter_upwards [solution,locus_limit.eventually back_system] with β h he
  have hu : system (locus β) = target β := (system_eq _ _ _).mpr h
  rwa [hu] at he

lemma free_target : ∀ᶠ D in 𝓝 0,
    free (target D) = locus (root D) ∧ parameter (locus (root D)) = D := by
  have ht := (target_smooth (j := 1)).continuous.tendsto 0
  have hf : Tendsto free (𝓝 0) (𝓝 seed) := by simpa using free_smooth.continuousAt.tendsto
  filter_upwards [ht.eventually full_free, (hf.comp ht).eventually solution_unique] with D h hu
  have htgt := congrArg Prod.snd h
  have he : Equations (root D) (free (target D)).2.1 (free (target D)).2.2 :=
    (system_eq _ _ _).mp (Prod.ext rfl htgt)
  obtain ⟨hz,hm⟩ := hu he
  have hh : free (target D) = locus (root D) := Prod.ext rfl (Prod.ext hz hm)
  exact ⟨hh,by rw [← hh]; exact congrArg Prod.fst h⟩

lemma root_parameter : ∀ᶠ β in 𝓝 0, root (parameter (locus β)) = β := by
  filter_upwards [solution,locus_limit.eventually free_full] with β h he
  have hu : system (locus β) = target β := (system_eq _ _ _).mpr h
  have htgt := congrArg Prod.snd hu
  have hf : full (locus β) = target (parameter (locus β)) := Prod.ext rfl htgt
  rw [hf] at he
  exact congrArg Prod.fst he

end CrossZero.Radius
