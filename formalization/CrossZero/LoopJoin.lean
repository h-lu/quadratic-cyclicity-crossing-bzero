module

public import CrossZero.LoopClock

@[expose] public section

/-! Glue at common states in physical time. The two halves will
meet at the same transverse hit of the fixed bottom section. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
open Saddle
variable {X : QuadField} {S T : Orbit} {p : Params} {z w b : Plane}
variable {v t u h a c ε Q : ℝ} {γ η : ℝ → Plane}

def joinAtZero (γ η : ℝ → Plane) (t : ℝ) := if t ≤ 0 then γ t else η t

lemma join_left (ht : t ≤ 0) : joinAtZero γ η t = γ t := ite_eq_left ht
lemma join_right (he : γ 0 = η 0) (ht : 0 ≤ t) : joinAtZero γ η t = η t := by
  rcases ht.eq_or_lt with h|h
  · subst t;rw [join_left le_rfl,he]
  exact ite_eq_right h.not_ge

lemma join_deriv (he : γ 0 = η 0)
    (hl : t ≤ 0 → HasDerivAt γ (X.eval (γ t)) t)
    (hr : 0 ≤ t → HasDerivAt η (X.eval (η t)) t) :
    HasDerivAt (joinAtZero γ η) (X.eval (joinAtZero γ η t)) t := by
  rcases lt_trichotomy t 0 with h|h|h
  · rw [join_left h.le]
    exact (hl h.le).congr_of_eventuallyEq
      (eventually_of_mem (ge_mem_nhds h) fun _ => join_left)
  · subst t
    have h₁ : HasDerivWithinAt (joinAtZero γ η) (X.eval (joinAtZero γ η 0)) (Iic 0) 0 := by
      rw [join_left le_rfl]
      exact (hl le_rfl).hasDerivWithinAt.congr (fun _ => join_left) (join_left le_rfl)
    have h₂ : HasDerivWithinAt (joinAtZero γ η) (X.eval (joinAtZero γ η 0)) (Ici 0) 0 := by
      rw [join_right he le_rfl]
      exact (hr le_rfl).hasDerivWithinAt.congr (fun _ => join_right he) (join_right he le_rfl)
    exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  rw [join_right he h.le]
  exact (hr h.le).congr_of_eventuallyEq
    (eventually_of_mem (le_mem_nhds h) fun _ => join_right he)

lemma Past.append (h : Past X z w S) (ht : 0 < t) (hd : Segment X η t)
    (he : η 0 = w) : Past X z (η t) (S ∪ η '' Icc 0 t) := by
  obtain ⟨γ,hγ,h₀,hz,rfl⟩ := h
  have hh := h₀.trans he.symm
  let u := fun s => joinAtZero γ η (s+t)
  have hlim : Tendsto u atBot (𝓝 z) := by
    have ha : Tendsto (fun s => s+t) atBot atBot := by
      refine tendsto_atBot.mpr fun y => ?_
      filter_upwards [eventually_le_atBot (y-t)] with s hs
      exact le_sub_iff_add_le.mp hs
    apply (hz.comp ha).congr'
    filter_upwards [ha.eventually (eventually_le_atBot 0)] with s hs
    exact (join_left hs).symm
  refine ⟨u,fun s hs => HasDerivAt.comp_add_const s t (join_deriv hh (hγ _)
    (fun h => hd _ ⟨h,add_le_of_nonpos_left hs⟩)),by dsimp only [u];rw [zero_add,
      join_right hh ht.le],hlim,?_⟩
  ext x
  simp only [mem_union,mem_insert_iff,mem_image,mem_Iic,mem_Icc]
  constructor
  · rintro ((rfl|⟨s,hs,rfl⟩)|⟨s,⟨hs,hst⟩,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s-t,by linarith,by dsimp only [u];rw [sub_add_cancel,join_left hs]⟩
    exact Or.inr ⟨s-t,sub_nonpos.mpr hst,
      by dsimp only [u];rw [sub_add_cancel,join_right hh hs]⟩
  rintro (rfl|⟨s,hs,rfl⟩)
  · exact Or.inl (Or.inl rfl)
  rcases le_total (s+t) 0 with h|h
  · exact Or.inl (Or.inr ⟨_,h,(join_left h).symm⟩)
  exact Or.inr ⟨_,⟨h,add_le_of_nonpos_left hs⟩,(join_right hh h).symm⟩

lemma Past.flip (h : Past (rev p).field z b S) :
    Past ((-1:ℝ) • p.field) (Params.reflect z) (Params.reflect b) (Params.reflect '' S) := by
  obtain ⟨γ,hγ,h₀,hz,rfl⟩ := h
  refine ⟨Params.reflect ∘ γ,?_,congrArg _ h₀,?_,?_⟩
  · intro t ht
    simpa only [rev_rev] using! reflect_deriv (p := rev p) (σ := 1)
      (by rw [one_smul];exact hγ t ht)
  · exact (show Continuous Params.reflect by unfold Params.reflect;fun_prop).continuousAt.tendsto.comp hz
  rw [image_insert_eq,image_image];rfl

end CrossZero.Transition
