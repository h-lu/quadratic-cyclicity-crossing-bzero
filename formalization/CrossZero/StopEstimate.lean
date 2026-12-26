module

public import CrossZero.DriftLogBound

@[expose] public section

/-! A lower bound on the contribution from a compact interval
just to the right of a limiting stop. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c l r t a C η ε : ℝ}
  {p : Settings} {b : Chart K n}

lemma closed_monotone {f : ℝ → ℝ} {x y : ℝ}
    (hd : ∀ t ∈ Icc x y, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : MonotoneOn f (Icc x y) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hd t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
  intro t ht
  obtain ⟨d,h₁,h₂⟩ := hd _ (interior_subset ht)
  rw [h₁.deriv]
  exact h₂

lemma Strip.monotone_cost (s : Strip b c p 1 ε) (hl : 0 < l)
    (ha : allowed b c p l 1) : MonotoneOn (b.cost c p l) (Icc l 1) := by
  apply closed_monotone
  intro t ht
  exact ⟨_,b.cost_deriv s.ratio.le hl ht.1 (c := c)
    (fun u hu => ha u (Icc_subset_Icc_right ht.2 hu)),
    div_nonneg ((show (0:ℝ) ≤ 1/2 by norm_num).trans
      (s.decay t (Icc_subset_Icc_left hl.le ht)).le) (ha t ht).le⟩

def Chart.partialCost (b : Chart K n) (c r : ℝ) (p : Settings) (l t : ℝ) :=
  (c*r)^2*b.cost c (p.stretch r) l (r*t)

lemma Strip.partial_deriv (s : Strip b c (p.stretch r) 1 ε) (hr : 0 < r)
    (hl : 0 < l) (ha : allowed b c (p.stretch r) l 1) (ht : r*t ∈ Icc l 1) :
    HasDerivAt (b.partialCost c r p l)
      (b.decay (c,ray (p.stretch r) (r*t))/(t*b.test c (r,p,t))) t := by
  have h : 0 < r*t := hl.trans_le ht.1
  have h₁ := pos_of_mul_pos_right h hr.le
  have h₂ := pos_of_mul_pos_right (show 0 < r*p.m from s.ratio) hr.le
  have h₃ := b.cost_deriv s.ratio.le hl ht.1 (c := c)
    (fun u hu => ha u (Icc_subset_Icc_right ht.2 hu))
  refine (((h₃.comp t ((hasDerivAt_id' t).const_mul r)).const_mul ((c*r)^2))).congr_deriv ?_
  have hc := s.scale
  have he := b.test_pi c hr (add_pos h₂ h₁).ne'
  have hp : 0 < b.test c (r,p,t) := by
    have hh := ha _ ht
    rw [Chart.heightSpeed,he] at hh
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hh h.le) (sq_nonneg _)
  rw [Chart.rate,Chart.heightSpeed,he]
  field_simp

def logWeight (a C : ℝ) := 1/(2*(a+1)*C)

lemma Strip.log_barrier (s : Strip b c (p.stretch r) 1 ε) (hr : 0 < r)
    (hl : 0 < l) (ha : allowed b c (p.stretch r) l 1)
    (h₀ : 0 < a) (hC : 0 < C) (hη : η ∈ Ioc (0:ℝ) 1)
    (h₁ : l ≤ r*(a+η)) (h₂ : r*(a+1) ≤ 1)
    (hb : ∀ t ∈ Icc (a+η) (a+1), b.test c (r,p,t) ≤ C*(t-a)) :
    -logWeight a C * Real.log η ≤ (c*r)^2*b.cost c (p.stretch r) l 1 := by
  have hf (t) (ht : t ∈ Icc (a+η) (a+1)) : r*t ∈ Icc l 1 :=
    ⟨h₁.trans (mul_le_mul_of_nonneg_left ht.1 hr.le),
      (mul_le_mul_of_nonneg_left ht.2 hr.le).trans h₂⟩
  let f (t) := b.partialCost c r p l t-logWeight a C * Real.log (t-a)
  have hmon : MonotoneOn f (Icc (a+η) (a+1)) := by
    apply closed_monotone
    intro t ht
    have h := hf _ ht
    have hu := hl.trans_le h.1
    have ht' : 0 < t-a := by linarith [ht.1,hη.1]
    have ht0 := pos_of_mul_pos_right hu hr.le
    have hm := pos_of_mul_pos_right (show 0 < r*p.m from s.ratio) hr.le
    have hp : 0 < b.test c (r,p,t) := by
      have hh := ha _ h
      rw [Chart.heightSpeed,b.test_pi c hr (add_pos hm ht0).ne'] at hh
      exact pos_of_mul_pos_right (pos_of_mul_pos_right hh hu.le) (sq_nonneg _)
    have hd := (((hasDerivAt_id' t).sub_const a).log ht'.ne').const_mul (logWeight a C)
    refine ⟨_,(s.partial_deriv hr hl ha h).sub hd,sub_nonneg.mpr ?_⟩
    have hL := s.decay _ (Icc_subset_Icc_left hl.le h)
    rw [logWeight]
    calc
      _ = (1/2)/((a+1)*(C*(t-a))) := by field_simp
      _ ≤ _ := by gcongr <;> first | exact ht.2 | exact hb _ ht
  have he : a+η ≤ a+1 := by linarith [hη.2]
  have h := hmon (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he
  simp only [f,Chart.partialCost,add_sub_cancel_left,Real.log_one,mul_zero,_root_.sub_zero] at h
  have hm := s.monotone_cost hl ha
  have hx := hf _ (left_mem_Icc.mpr he)
  have hy := hf _ (right_mem_Icc.mpr he)
  have h₃ := hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  rw [Chart.cost_self] at h₃
  have h₄ := hm hy (right_mem_Icc.mpr (hy.1.trans hy.2)) hy.2
  nlinarith [mul_nonneg (sq_nonneg (c*r)) h₃,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (c*r))]

end CrossZero.Horizontal
