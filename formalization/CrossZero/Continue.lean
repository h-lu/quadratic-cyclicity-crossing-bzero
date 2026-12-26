module

public import CrossZero.Annulus

@[expose] public section

/-! A continuation argument using only the local Picard theorem and
compact trapping. No assumption of global completeness for quadratic
fields is made. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {K : Orbit} {X : QuadField} {z : Plane}

lemma uniform_segment (X : QuadField) (hc : IsCompact K) :
    ∃ d > 0, ∀ z ∈ K, ∃ γ, Segment X γ d ∧ γ 0 = z := by
  refine hc.induction_on (p := fun U => ∃ d > 0, ∀ z ∈ U, ∃ γ, Segment X γ d ∧ γ 0 = z)
    ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by simp⟩
  · intro s t hst ih
    obtain ⟨d,hd,h⟩ := ih
    exact ⟨d,hd,fun z hz => h _ (hst hz)⟩
  · intro s t ih ih'
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨e,he,h'⟩ := ih'
    refine ⟨min d e,lt_min hd he,?_⟩
    rintro z (hz|hz)
    · obtain ⟨γ,hγ,hz'⟩ := h z hz
      exact ⟨γ,fun t ht => hγ t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩,hz'⟩
    · obtain ⟨γ,hγ,hz'⟩ := h' z hz
      exact ⟨γ,fun t ht => hγ t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩,hz'⟩
  · intro x hx
    have hcd : ContDiffAt ℝ 1 X.eval x :=
      ((contDiff_quadField_eval.comp (contDiff_const.prodMk contDiff_id)).of_le
        (by simp)).contDiffAt
    obtain ⟨r,hr,ε,hε,h⟩ :=
      hcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨Metric.closedBall x r,mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr),
      ε/2,half_pos hε,?_⟩
    intro u hu
    obtain ⟨γ,hγ,hγ'⟩ := h u hu
    exact ⟨γ,fun t ht => hγ' t ⟨by linarith [ht.1],by linarith [ht.2]⟩,hγ⟩

/-- If every segment from z stays trapped, it can be continued to
arbitrary positive time. -/
lemma long_segments (hc : IsCompact K) (hz : z ∈ K)
    (ht : ∀ γ T, Segment X γ T → γ 0 = z → ∀ t ∈ Icc 0 T, γ t ∈ K) (T : ℝ) :
    ∃ γ, Segment X γ T ∧ γ 0 = z := by
  obtain ⟨d,hd,he⟩ := uniform_segment X hc
  have h (n : ℕ) : ∃ γ, Segment X γ (n*d) ∧ γ 0 = z := by
    induction n with
    | zero =>
      obtain ⟨γ,hγ,hz'⟩ := he _ hz
      exact ⟨γ,fun t ht => hγ t ⟨ht.1,by simpa using ht.2.trans (by simp [hd.le] : (↑(0:ℕ):ℝ)*d ≤ d)⟩,hz'⟩
    | succ n ih =>
      obtain ⟨γ,hγ,hγ₀⟩ := ih
      have hn : 0 ≤ (n:ℝ)*d := by positivity
      obtain ⟨η,hη,hη₀⟩ := he _ (ht _ _ hγ hγ₀ _ (right_mem_Icc.mpr hn))
      obtain ⟨u,hu,h₁,_⟩ := hγ.join hη hη₀.symm
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ⟨u,hu,(h₁ 0 hn).trans hγ₀⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  obtain ⟨γ,hγ,hγ₀⟩ := h n
  exact ⟨γ,fun t hi => hγ t ⟨hi.1,hi.2.trans ((div_lt_iff₀ hd).mp hn).le⟩,hγ₀⟩

theorem forward_complete (hc : IsCompact K) (hz : z ∈ K)
    (ht : ∀ γ T, Segment X γ T → γ 0 = z → ∀ t ∈ Icc 0 T, γ t ∈ K) :
    ∃ γ : ℝ → Plane, γ 0 = z ∧ (∀ t ≥ 0, HasDerivAt γ (X.eval (γ t)) t) ∧
      ∀ t ≥ 0, γ t ∈ K := by
  choose u hu hu₀ using long_segments hc hz ht
  let γ := fun t => if t ≤ 0 then u 1 t else u t t
  have h0 : γ 0 = z := by simp [γ,hu₀]
  have he (t : ℝ) (_ht : 0 ≤ t) (s : ℝ) (hs : s ∈ Icc 0 t) : γ s = u t s := by
    rcases hs.1.eq_or_lt with e|e
    · rw [← e,h0,hu₀]
    · rw [show γ s = u s s by simp [γ,e.not_ge]]
      exact (hu s).unique (hu t) ((hu₀ _).trans (hu₀ _).symm) (right_mem_Icc.mpr e.le) hs
  refine ⟨γ,h0,?_,?_⟩
  · intro t ht'
    rcases ht'.eq_or_lt with e|e
    · subst t
      have heq : γ =ᶠ[𝓝 0] u 1 := by
        filter_upwards [ge_mem_nhds (show (0:ℝ) < 1 by norm_num)] with s hs
        rcases le_total s 0 with h|h
        · exact ite_eq_left h
        · exact he 1 zero_le_one s ⟨h,hs⟩
      rw [heq.eq_of_nhds]
      exact (hu 1 0 (left_mem_Icc.mpr zero_le_one)).congr_of_eventuallyEq heq
    · have hh : t < t+1 := by linarith
      have heq : γ =ᶠ[𝓝 t] u (t+1) :=
        Filter.eventually_of_mem (Icc_mem_nhds e hh) (he _ (e.trans hh).le)
      rw [heq.eq_of_nhds]
      exact (hu _ _ ⟨e.le,hh.le⟩).congr_of_eventuallyEq heq
  · intro t ht'
    rw [he t ht' _ (right_mem_Icc.mpr ht')]
    exact ht _ _ (hu t) (hu₀ t) _ (right_mem_Icc.mpr ht')

end CrossZero
