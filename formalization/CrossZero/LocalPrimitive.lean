module

public import CrossZero.CountedRolle

@[expose] public section

/-! A local coordinate with a prescribed positive derivative. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

lemma local_primitive {w : ℝ → ℝ} {z : ℝ} (h : ∀ᶠ r in 𝓝 z, ContinuousAt w r ∧ 0 < w r) :
    ∃ P : ℝ → ℝ, Function.Injective P ∧ ∀ᶠ r in 𝓝 z, HasDerivAt P (w r) r := by
  obtain ⟨ε,hε,he⟩ := (nhds_basis_Icc_pos z).eventually_iff.mp h
  have hl : z-ε < z := by linarith
  have hu : z < z+ε := by linarith
  have hb := (hl.trans hu).le
  let W := fun t : ℝ => w (clampIcc _ _ hb t)
  have hw : Continuous W :=
    (continuousOn_iff_continuous_domRestrict.mp fun r hr =>
      (he hr).1.continuousWithinAt).comp (continuous_clampIcc _ _ hb)
  let P := fun t => ∫ r in z..t, W r
  have hd (t) : HasDerivAt P (W t) t :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable z t)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have hm : StrictMono P := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]
    exact (he (clampIcc _ _ hb t).property).2
  refine ⟨P,hm.injective,?_⟩
  filter_upwards [Icc_mem_nhds hl hu] with t ht
  simpa only [W,clampIcc_of_mem hb ht] using hd t

theorem eq_of_common_derivative {f g : ℝ → ℝ} {x : ℝ}
    (he : f x = g x) (h : ∀ᶠ y in 𝓝 x, ∃ d, HasDerivAt f d y ∧ HasDerivAt g d y) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨a,b,hx,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have hd (y) (hy : y ∈ Ioo a b) : ∃ d, HasDerivAt f d y ∧ HasDerivAt g d y := hi hy
  have h₁ : DifferentiableOn ℝ f (Ioo a b) :=
    fun y hy => (hd _ hy).choose_spec.1.differentiableAt.differentiableWithinAt
  have h₂ : DifferentiableOn ℝ g (Ioo a b) :=
    fun y hy => (hd _ hy).choose_spec.2.differentiableAt.differentiableWithinAt
  have heq : EqOn (deriv f) (deriv g) (Ioo a b) := by
    intro y hy
    obtain ⟨_,h₁',h₂'⟩ := hd _ hy
    exact h₁'.deriv.trans h₂'.deriv.symm
  have he' := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo h₁ h₂ heq hx he
  exact (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono fun _ hy => he' hy

theorem not_isolated_of_eventually_zero {f : ℝ → ℝ} {x : ℝ}
    (h : ∀ᶠ t in 𝓝 x, f t = 0) : ¬ IsolatedZero f x := by
  intro hi
  obtain ⟨t,⟨ht,he⟩,hu⟩ := ((h.and hi).filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ t in 𝓝[>] x, x < t from self_mem_nhdsWithin)).exists
  exact hu.ne' (he.mp ht)

end CrossZero
