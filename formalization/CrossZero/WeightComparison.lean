module

public import CrossZero.WeightEquation

@[expose] public section

/-! At a stop the product must vanish. Away from stops the
integrating factor makes the product nonincreasing and, before
the outlet, constant. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero.Horizontal.Weight
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c l r t ε : ℝ} {p : Settings}
variable (w : Weight b N)

lemma stopped (he : w.Equation c) (hs : Strip b c p 1 ε)
    (hk : ∀ u ∈ Icc (0:ℝ) 1, ray p u ∈ K)
    (hl : l ∈ Ioc (0:ℝ) 1) (ha : ¬ allowed b c p l 1) :
    w.product c p l = 0 := by
  unfold allowed at ha
  push Not at ha
  obtain ⟨r,hr,hsr⟩ := ha
  have hd (u) (hu : u ∈ Icc (0:ℝ) 1) : 0 < b.decay (c,ray p u) :=
    lt_trans (by norm_num) (hs.decay u hu)
  have h0 := w.zero he hs.ratio (hk 0 (by simp)) (hd 0 (by simp))
  refine vanishing_max (H := fun t => b.decay (c,ray p t)) (hl.1.trans_le hr.1)
    (fun t ht => ((continuousAt_id.pow N).mul
      (w.restrict_c c hs.ratio ht.1)).continuousWithinAt)
    h0 hsr ?_ l ⟨hl.1.le,hr.1⟩
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.trans hr.2⟩
  obtain ⟨a,ha,he'⟩ := w.equation he hs.ratio.le ht.1 (hk _ ht')
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht'.2),mul_zero,
    _root_.sub_zero] at he'
  exact ⟨hd _ ht',a,ha,he'⟩

def balanced (c : ℝ) (p : Settings) (l t : ℝ) :=
  Real.exp (-b.cost c p l t)*w.product c p t

@[simp] lemma balanced_start (c : ℝ) (p : Settings) (l : ℝ) :
    w.balanced c p l l = w.product c p l := by simp [balanced]

lemma balanced_deriv (he : w.Equation c) (hm : 0 ≤ p.m) (hl : 0 < l)
    (ht : l ≤ t) (ha : allowed b c p l t) (hk : ray p t ∈ K) :
    HasDerivAt (w.balanced c p l)
      (-Real.exp (-b.cost c p l t)*t^N*Real.smoothTransition (t-1)/b.heightSpeed c p t) t := by
  obtain ⟨a,h₁,h₂⟩ := w.equation he hm (hl.trans_le ht) hk
  have hs := (ha t (right_mem_Icc.mpr ht)).ne'
  refine (((b.cost_deriv hm hl ht ha).neg.exp).mul h₁).congr_deriv ?_
  simp only [Chart.rate,Pi.neg_apply]
  field_simp
  linear_combination h₂

lemma comparison (he : w.Equation c) (hm : 0 ≤ p.m) (hl : 0 < l)
    (hr : l ≤ r) (ha : allowed b c p l r) (hk : ∀ t ∈ Icc l r, ray p t ∈ K) :
    w.balanced c p l r ≤ w.product c p l ∧
    (r ≤ 1 → w.product c p l = w.balanced c p l r) := by
  have hd (t) (ht : t ∈ Icc l r) := w.balanced_deriv he hm hl ht.1
    (fun u hu => ha u (Icc_subset_Icc_right ht.2 hu)) (hk t ht)
  have hc : ContinuousOn (w.balanced c p l) (Icc l r) :=
    fun t ht => (hd _ ht).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ (w.balanced c p l) (interior (Icc l r)) :=
    fun t ht => (hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt
  have h₁ : AntitoneOn (w.balanced c p l) (Icc l r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc hf ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hd _ ht').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le)
        (pow_nonneg (hl.le.trans ht'.1) _)) (Real.smoothTransition.nonneg _)) (ha _ ht').le
  have h₂ := h₁ (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  rw [balanced_start] at h₂
  refine ⟨h₂,fun hr' => le_antisymm ?_ h₂⟩
  have h₃ : MonotoneOn (w.balanced c p l) (Icc l r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hf ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hd _ ht').deriv,Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (ht'.2.trans hr')),mul_zero,zero_div]
  simpa only [balanced_start] using h₃ (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr

end CrossZero.Horizontal.Weight
