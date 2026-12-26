module

public import CrossZero.TimeTrack

@[expose] public section

/-! Unit-time arcs of a smooth field on an open domain. The integral
identity gives a representative differentiable at both endpoints. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace CrossZero.Fiber

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Λ × E → E} {U : Set (Λ × E)} {p : Λ} {x : E} {u w : ℝ → E} {n : ℕ}

structure Arc (F : Λ × E → E) (U : Set (Λ × E)) (p : Λ) (x : E) (u : ℝ → E) : Prop where
  start : u 0 = x
  mem : ∀ t ∈ I, (p,u t) ∈ U
  ode : ∀ t ∈ I, HasDerivAt u (F (p,u t)) t

def endMap (F : Λ × E → E) (U : Set (Λ × E)) (z : Λ × E) :=
  (Classical.epsilon (Arc F U z.1 z.2)) 1

lemma Arc.unique (h : Arc F U p x u) (hw : Arc F U p x w)
    (hc : ∀ y ∈ U, ContDiffAt ℝ 1 F y) : EqOn u w I := by
  have hu : ContinuousOn u I := fun t ht => (h.ode _ ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn w I := fun t ht => (hw.ode _ ht).continuousAt.continuousWithinAt
  let s := (u '' I) ∪ (w '' I)
  have hs : IsCompact s := (isCompact_Icc.image_of_continuousOn hu).union
    (isCompact_Icc.image_of_continuousOn hv)
  have hl : LocallyLipschitzOn s (fun z => F (p,z)) := by
    intro z hz
    have hm : (p,z) ∈ U := by
      rcases hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · exact h.mem _ ht
      · exact hw.mem _ ht
    obtain ⟨K,t,ht,hK⟩ := ((hc _ hm).comp z (f := fun v => (p,v))
      (contDiffAt_const.prodMk contDiffAt_id)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hs
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y => F (p,y)) (s := fun _ => s)
    (fun _ _ => hK) hu (fun _ ht => (h.ode _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl (mem_image_of_mem u (Ico_subset_Icc_self ht)))
    hv (fun _ ht => (hw.ode _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr (mem_image_of_mem w (Ico_subset_Icc_self ht)))
    (h.start.trans hw.start.symm)

lemma Arc.end_eq (h : Arc F U p x u) (hc : ∀ y ∈ U, ContDiffAt ℝ 1 F y) :
    endMap F U (p,x) = u 1 :=
  (h.unique (Classical.epsilon_spec (show ∃ w, Arc F U p x w from ⟨_,h⟩)) hc
    (right_mem_Icc.mpr zero_le_one)).symm

theorem Arc.local [CompleteSpace Λ] [CompleteSpace E] (h : Arc F U p x u) (ho : IsOpen U)
    (hc : ∀ y ∈ U, ContDiffAt ℝ (n+1:ℕ) F y) :
    ContDiffAt ℝ (n+1:ℕ) (endMap F U) (p,x) ∧
      ∀ᶠ z in 𝓝 (p,x), ∃ w, Arc F U z.1 z.2 w ∧ endMap F U z = w 1 := by
  have hd : ContDiffOn ℝ (n+1:ℕ) F U := fun y hy => (hc y hy).contDiffWithinAt
  obtain ⟨S⟩ := exists_finiteSolution (lam₀ := p) (a := 0) le_rfl zero_le_one
    ho hd h.mem h.start (fun _ ht => (h.ode _ ht).hasDerivWithinAt)
  let end₁ : I := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  have he : ∀ᶠ z in 𝓝 (p,x), (∃ w, Arc F U z.1 z.2 w ∧ endMap F U z = w 1) ∧
      endMap F U z = S.solMap z end₁ := by
    filter_upwards [S.solMap_integral,S.solMap_mem] with z hi hm
    let f (t : ℝ) := F (z.1,S.solMap z (clampIcc 0 1 zero_le_one t))
    let g (t : ℝ) := z.2 + ∫ s in (0:ℝ)..t, f s
    have hf : Continuous f := hd.continuousOn.comp_continuous
      (continuous_const.prodMk ((S.solMap z).continuous.comp (continuous_clampIcc _ _ zero_le_one)))
      (fun t => hm _)
    have hg (t) (ht : t ∈ I) : g t = S.solMap z ⟨t,ht⟩ := (hi le_rfl zero_le_one ⟨t,ht⟩).symm
    have ha : Arc F U z.1 z.2 g := by
      refine ⟨by simp [g],fun t ht => by rw [hg t ht];exact hm _,fun t ht => ?_⟩
      have hd' := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
        (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add z.2
      have hh : clampIcc 0 1 zero_le_one t = ⟨t,ht⟩ := Subtype.ext (clampIcc_of_mem zero_le_one ht)
      refine hd'.congr_deriv ?_
      simp only [f,hh,hg t ht]
    have hh := ha.end_eq (fun y hy => (hc _ hy).of_le (by simp))
    exact ⟨⟨g,ha,hh⟩,hh.trans (hg _ end₁.property)⟩
  exact ⟨((ContinuousMap.evalCLM ℝ (M := E) end₁).contDiff.contDiffAt.comp (p,x)
    S.contDiff_solMap).congr_of_eventuallyEq (he.mono fun _ hz => hz.2),
    he.mono fun _ hz => hz.1⟩

end CrossZero.Fiber
