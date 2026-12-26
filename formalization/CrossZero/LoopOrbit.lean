module

public import CrossZero.LoopSaddle

@[expose] public section

attribute [local instance 2000] CrossZero.IsPeriodicOrbit._proof_1

/-! A nonconstant complete solution with both limits equal to the
upper saddle. No finite point of the orbit is repeated. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
open Saddle
variable {X : QuadField} {S T : Orbit} {p : Params} {z w b : Plane}
variable {v t u h a c ε Q : ℝ} {γ η : ℝ → Plane}

def Homoclinic (X : QuadField) (z : Plane) (S : Orbit) :=
  UpperSaddle X z ∧ ∃ γ : ℝ → Plane,
    (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧ Bottom (γ 0) ∧
    Tendsto γ atBot (𝓝 z) ∧ Tendsto γ atTop (𝓝 z) ∧
    Function.Injective γ ∧ z ∉ range γ ∧ S = insert z (range γ)

lemma no_repeat (hd : ∀ t, HasDerivAt γ (X.eval (γ t)) t)
    (hz : Tendsto γ atTop (𝓝 z)) (hne : γ 0 ≠ z) : Function.Injective γ := by
  have hh {s t : ℝ} (h : s < t) (he : γ s = γ t) : False := by
    have hp : Function.Periodic γ (t-s) := by
      have ha (v : ℝ) := HasDerivAt.comp_add_const v (t-s) (hd (v+(t-s)))
      exact quadField_ode_unique_univ (X := X) (γ₁ := fun v => γ (v+(t-s))) (t₀ := s)
        ha hd (by rw [add_sub_cancel,he])
    have ht : Tendsto (fun n : ℕ => (n:ℝ)*(t-s)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)
    have h' : Tendsto (γ ∘ fun n : ℕ => (n:ℝ)*(t-s)) atTop (𝓝 (γ 0)) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => by simpa using (hp.nat_mul n 0).symm
    exact hne (tendsto_nhds_unique h' (hz.comp ht))
  intro s t he
  exact le_antisymm (not_lt.mp fun h => hh h he.symm) (not_lt.mp fun h => hh h he)

lemma Past.close (hl : Past X z b S) (hr : Past ((-1:ℝ) • X) z b T)
    (hb : Bottom b) (hs : UpperSaddle X z) : Homoclinic X z (S ∪ T) := by
  obtain ⟨γ,hγ,h₀,hz,rfl⟩ := hl
  obtain ⟨η,hη,h₁,hw,rfl⟩ := hr
  let f := fun t => η (-t)
  have he : γ 0 = f 0 := by simp [f,h₀,h₁]
  let u := joinAtZero γ f
  have hu : u 0 = b := (join_left le_rfl).trans h₀
  have hn : u 0 ≠ z := by
    intro e
    rw [← e,hu] at hs
    linarith [hb.2,hs.1]
  have hd (t) : HasDerivAt u (X.eval (u t)) t := by
    apply join_deriv he (hγ t)
    intro ht
    have h := (hη (-t) (neg_nonpos.mpr ht)).scomp t (hasDerivAt_id' t).neg
    rw [QuadField.eval_smul,neg_one_smul,neg_one_smul,neg_neg] at h
    exact h
  have hf : Tendsto u atTop (𝓝 z) := by
    apply (hw.comp tendsto_neg_atTop_atBot).congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (join_right he ht).symm
  refine ⟨hs,u,hd,by rwa [hu],hz.congr' ?_,hf,no_repeat hd hf hn,?_,?_⟩
  · filter_upwards [eventually_le_atBot 0] with t ht
    exact (join_left ht).symm
  · rintro ⟨t,ht⟩
    exact hn (quadField_ode_unique_univ (γ₂ := fun _ => z) hd
      (fun s => by rw [hs.2.1];exact hasDerivAt_const s z) ht 0)
  ext x
  simp only [mem_union,mem_insert_iff,mem_image,mem_Iic,mem_range]
  constructor
  · rintro ((rfl|⟨t,ht,rfl⟩)|(rfl|⟨t,ht,rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr ⟨_,join_left ht⟩
    · exact Or.inl rfl
    exact Or.inr ⟨-t,(join_right he (neg_nonneg.mpr ht)).trans (by simp [f])⟩
  rintro (rfl|⟨t,rfl⟩)
  · exact Or.inl (Or.inl rfl)
  rcases le_total t 0 with h|h
  · exact Or.inl (Or.inr ⟨t,h,(join_left h).symm⟩)
  exact Or.inr (Or.inr ⟨-t,neg_nonpos.mpr h,(join_right he h).symm⟩)

end CrossZero.Transition
