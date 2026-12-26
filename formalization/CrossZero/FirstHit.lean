module

public import CrossZero.Geometry

@[expose] public section

attribute [local instance 2000] CrossZero.IsPeriodicOrbit._proof_1

/-! Genuine hits of a transversal by solutions of one quadratic field.
The section is a predicate on the original plane. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

def Segment (X : QuadField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt γ (X.eval (γ t)) t

/-- Earliest positive hit, including both the elapsed time and the
actual endpoint. -/
def FirstHit (X : QuadField) (z : Plane) (S : Plane → Prop) (T : ℝ) (w : Plane) : Prop :=
  0 < T ∧ S w ∧ ∃ γ, Segment X γ T ∧ γ 0 = z ∧ γ T = w ∧ ∀ t ∈ Ioo 0 T, ¬S (γ t)

variable {X : QuadField} {γ γ' : ℝ → Plane} {T T' : ℝ} {S : Plane → Prop} {z w w' : Plane}

lemma Segment.unique (h : Segment X γ T) (h' : Segment X γ' T')
    (he : γ 0 = γ' 0) {t : ℝ} (ht : t ∈ Icc 0 T) (ht' : t ∈ Icc 0 T') :
    γ t = γ' t :=
  quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.mpr ht.1)
    (fun s hs => (h s ⟨hs.1,hs.2.trans ht.2⟩).hasDerivWithinAt)
    (fun s hs => (h' s ⟨hs.1,hs.2.trans ht'.2⟩).hasDerivWithinAt) he _ (right_mem_Icc.mpr ht.1)

lemma Segment.continuousOn (h : Segment X γ T) : ContinuousOn γ (Icc 0 T) :=
  fun t ht => (h t ht).continuousAt.continuousWithinAt

lemma Segment.reverse (h : Segment X γ T) :
    Segment ((-1:ℝ) • X) (fun t => γ (T-t)) T := by
  intro t ht
  rw [QuadField.eval_smul,neg_one_smul]
  exact HasDerivAt.comp_const_sub T t (h _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)

lemma Segment.unreverse (h : Segment ((-1:ℝ) • X) γ T) :
    Segment X (fun t => γ (T-t)) T := by
  simpa only [smul_smul,neg_mul_neg,one_mul,one_smul] using h.reverse

lemma FirstHit.time_le (h : FirstHit X z S T w) (h' : FirstHit X z S T' w') :
    T ≤ T' := by
  obtain ⟨hT,_,γ,hd,hz,_,he⟩ := h
  obtain ⟨hT',hw',γ',hd',hz',hw'',_⟩ := h'
  by_contra! hlt
  exact he _ ⟨hT',hlt⟩ (by rwa [hd.unique hd' (hz.trans hz'.symm)
    ⟨hT'.le,hlt.le⟩ (right_mem_Icc.mpr hT'.le),hw''])

theorem FirstHit.unique (h : FirstHit X z S T w) (h' : FirstHit X z S T' w') :
    T = T' ∧ w = w' := by
  have ht := le_antisymm (h.time_le h') (h'.time_le h)
  subst T'
  obtain ⟨hT,_,γ,hd,hz,hw,_⟩ := h
  obtain ⟨_,_,γ',hd',hz',hw',_⟩ := h'
  have hT' := right_mem_Icc.mpr hT.le
  exact ⟨rfl,hw.symm.trans ((hd.unique hd' (hz.trans hz'.symm) hT' hT').trans hw')⟩

/-- Gluing two oppositely directed shots with the same endpoints.
No return-map or trapping hypotheses are used. -/
theorem Segment.close (h : Segment X γ T) (h' : Segment ((-1:ℝ) • X) γ' T')
    (hT : 0 < T) (hT' : 0 < T') (ha : γ 0 = γ' 0) (hb : γ T = γ' T')
    (hne : γ T ≠ γ 0) :
    ∃ Γ : Orbit, IsPeriodicOrbit X Γ ∧ γ 0 ∈ Γ ∧ γ T ∈ Γ ∧
      ∀ z, z ∈ Γ ↔ z ∈ γ '' Icc 0 T ∨ z ∈ γ' '' Icc 0 T' := by
  obtain ⟨u,hu,h₁,h₂⟩ := concat_within_two (X := X) (u := γ) (v := fun t => γ' (T'-t))
    hT hT' (fun t ht => (h t ht).hasDerivWithinAt)
    (fun t ht => (h'.unreverse t ht).hasDerivWithinAt) (by simpa using hb)
  have h0 := h₁ _ (left_mem_Icc.mpr hT.le)
  have ht := h₁ _ (right_mem_Icc.mpr hT.le)
  have htot := add_pos hT hT'
  have hlt : T < T+T' := by linarith
  have hc : u (T+T') = u 0 := by
    rw [h₂ _ (right_mem_Icc.mpr hlt.le),add_sub_cancel_left,sub_self,h0,ha]
  refine ⟨_,isPeriodicOrbit_of_closed_integral_curve htot hu hc
    ⟨T,⟨hT.le,hlt⟩,by rwa [ht,h0]⟩,⟨0,left_mem_Icc.mpr htot.le,h0⟩,⟨T,⟨hT.le,hlt.le⟩,ht⟩,?_⟩
  intro z
  constructor
  · rintro ⟨s,hs,rfl⟩
    rcases le_total s T with hle|hle
    · exact .inl ⟨s,⟨hs.1,hle⟩,(h₁ _ ⟨hs.1,hle⟩).symm⟩
    · exact .inr ⟨T'-(s-T),⟨by linarith [hs.2],by linarith⟩,(h₂ _ ⟨hle,hs.2⟩).symm⟩
  · rintro (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
    · exact ⟨s,⟨hs.1,hs.2.trans hlt.le⟩,h₁ _ hs⟩
    · have hi : T+T'-s ∈ Icc T (T+T') := ⟨by linarith [hs.2],sub_le_self _ hs.1⟩
      exact ⟨_,⟨hT.le.trans hi.1,hi.2⟩,by rw [h₂ _ hi]; congr 1; ring⟩

theorem FirstHit.close (h : FirstHit X z S T w) (h' : FirstHit ((-1:ℝ) • X) z S T' w)
    (hne : z ≠ w) : ∃ Γ : Orbit, IsPeriodicOrbit X Γ ∧ z ∈ Γ ∧ w ∈ Γ := by
  obtain ⟨hT,_,γ,hd,hz,hw,_⟩ := h
  obtain ⟨hT',_,γ',hd',hz',hw',_⟩ := h'
  obtain ⟨Γ,hΓ,ha,hb,_⟩ := hd.close hd' hT hT' (hz.trans hz'.symm) (hw.trans hw'.symm)
    (by rw [hz,hw]; exact hne.symm)
  exact ⟨Γ,hΓ,hz ▸ ha,hw ▸ hb⟩

end CrossZero
