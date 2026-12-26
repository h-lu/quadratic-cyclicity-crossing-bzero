module

public import CrossZero.Trapping

@[expose] public section

/-! A compactness argument for eventual turning. If the velocity
keeps one sign, a bounded auxiliary function would grow at a
uniformly positive rate. This excludes approach to a stopping level. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {K : Orbit} {A B U V : Plane → ℝ} {γ : ℝ → Plane}

lemma compact_positive_combination (hc : IsCompact K) (ha : Continuous A) (hb : Continuous B)
    (h : ∀ z ∈ K, A z = 0 → 0 < B z) :
    ∃ c : ℝ, ∀ z ∈ K, 0 ≤ A z → 0 < c*A z + B z := by
  refine hc.induction_on (p := fun S => ∃ c : ℝ, ∀ z ∈ S, 0 ≤ A z → 0 < c*A z + B z)
    ⟨0,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨c,hc'⟩
    exact ⟨c,fun z hz => hc' z (hst hz)⟩
  · rintro s t ⟨c,hc'⟩ ⟨d,hd'⟩
    refine ⟨max c d,?_⟩
    rintro z (hz|hz) h₀
    · exact (hc' z hz h₀).trans_le (by gcongr; exact le_max_left _ _)
    · exact (hd' z hz h₀).trans_le (by gcongr; exact le_max_right _ _)
  · intro z hz
    obtain ⟨c,hc'⟩ : ∃ c, 0 < c*A z + B z := by
      by_cases he : A z = 0
      · exact ⟨0,by simpa using h z hz he⟩
      · exact ⟨(1-B z)/A z,by rw [div_mul_cancel₀ _ he]; linarith⟩
    have hn := ((continuous_const.mul ha).add hb).continuousAt.eventually (lt_mem_nhds hc')
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hn,c,fun _ hw _ => hw⟩

lemma no_uniform_rise (hc : IsCompact K) (hu : Continuous U) (hv : Continuous V)
    (hp : ∀ z ∈ K, 0 < V z) {s : ℝ} (hK : ∀ t ≥ s, γ t ∈ K)
    (hd : ∀ t ≥ s, HasDerivAt (fun t => U (γ t)) (V (γ t)) t) : False := by
  have hne : K.Nonempty := ⟨_,hK _ le_rfl⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hne hv.continuousOn
  obtain ⟨y,_,hM⟩ := hc.exists_isMaxOn hne hu.continuousOn
  have h₀ := hp x hx
  obtain ⟨T,hT⟩ := exists_gt (max s (s+(U y-U (γ s))/V x))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hT
  have h₃ := (div_lt_iff₀ h₀).mp (lt_sub_iff_add_lt'.mpr h₂)
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (fun t => U (γ t)) (fun t => V (γ t))
    h₁ (fun t ht => (hd _ ht.1).continuousAt.continuousWithinAt) (fun t ht => hd _ ht.1.le)
  have h₄ := (le_div_iff₀ (sub_pos.mpr h₁)).mp ((hm (hK _ hc'.1.le)).trans_eq he)
  rw [mul_comm] at h₄
  exact h₃.not_ge (h₄.trans (sub_le_sub (hM (hK _ h₁.le)) le_rfl))

/-- A bounded path on which U'=A, V'=B, B positive at all zeros
of A, cannot have A eventually nonnegative. -/
theorem later_negative (hc : IsCompact K) (hu : Continuous U) (ha : Continuous A)
    (hv : Continuous V) (hb : Continuous B) (h : ∀ z ∈ K, A z = 0 → 0 < B z)
    (hK : ∀ t ≥ 0, γ t ∈ K) (hd : ∀ t ≥ 0, HasDerivAt (fun t => U (γ t)) (A (γ t)) t)
    (hd' : ∀ t ≥ 0, HasDerivAt (fun t => V (γ t)) (B (γ t)) t) {s : ℝ} (hs : 0 ≤ s) :
    ∃ t > s, A (γ t) < 0 := by
  by_contra! hn
  obtain ⟨c,hh⟩ := compact_positive_combination hc ha hb h
  have hc' : IsCompact (K ∩ {z | 0 ≤ A z}) := hc.inter_right (isClosed_le continuous_const ha)
  have hs' : s < s+1 := by linarith
  apply no_uniform_rise (γ := γ) (s := s+1) hc'
    (U := fun z => c*U z + V z) (V := fun z => c*A z + B z)
    ((continuous_const.mul hu).add hv) ((continuous_const.mul ha).add hb)
    (fun _ hz => hh _ hz.1 hz.2)
  · exact fun t ht => ⟨hK t (hs.trans (hs'.le.trans ht)),hn _ (hs'.trans_le ht)⟩
  · intro t ht
    have ht' := hs.trans (hs'.le.trans ht)
    exact ((hd t ht').const_mul c).add (hd' t ht')

end CrossZero
