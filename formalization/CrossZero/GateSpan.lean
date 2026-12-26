module

public import CrossZero.GateComparison
public import CrossZero.PatternInterval

@[expose] public section

/-! Inward propagation of genuine passage, and a one-sided
test transferring signs at an actual cut to the far end. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {a k c v Q ε l r t d : ℝ} {K : Set BasePoint} {n N : ℕ}
    {b : Chart K (n+1)} {w : Weight b (N+1)} {p : Settings}
variable {q y z u j m : ℝ → ℝ}

lemma Motion.increase (h : ∀ t ∈ Icc l r, Motion m y u t ∧ 0 < y t) :
    MonotoneOn y (Icc l r) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (h t ht).1.deriv.continuousAt.continuousWithinAt)
  intro t ht
  obtain ⟨h',hy⟩ := h t (interior_subset ht)
  rw [h'.deriv.deriv]
  exact div_pos (mul_pos hy h'.speed) h'.clock

lemma Moving.interior (h : ∀ t ∈ Icc l r, Moving w c v p q m y z u j t)
    (hr : ∀ t ∈ Icc l r, (p.actual c).regular (q t))
    (ho : (p.actual c).passes (q l)) :
    ∀ t ∈ Icc l r, (p.actual c).openTurn (q t) := by
  have hl := Motion.increase (fun t ht => ⟨(h t ht).left,(h t ht).gates.left.sign⟩)
  have hh := Motion.increase (fun t ht => ⟨(h t ht).right,(h t ht).gates.right.sign⟩)
  intro t ht
  have he := left_mem_Icc.mpr (ht.1.trans ht.2)
  exact ((h t ht).gates.open_iff (hr t ht)).mp
    ((h l he).gates.interior (h t ht).gates (hl he ht ht.1) (hh he ht ht.1) ho)

namespace Peak
variable {D R : ℝ → ℝ} {β A C : ℝ}

lemma Prefix.at_end (hu : l ≤ r) (hc : Prefix D β (q r))
    (hs : ∀ t ∈ Icc l r, DifferentiableAt ℝ D (q t))
    (hq : ∀ t ∈ Icc l r, ∃ d < 0, HasDerivAt q d t)
    (hp : (0 ≤ β → 0 ≤ deriv D (q l) → ∀ t ∈ Icc l r, 0 ≤ deriv D (q t)) ∧
      (β ≤ 0 → deriv D (q l) ≤ 0 → ∀ t ∈ Icc l r, deriv D (q t) ≤ 0)) :
    Prefix D β (q l) := by
  have hd (t) (ht : t ∈ Icc l r) : ∃ d < 0, HasDerivAt (D ∘ q) (deriv D (q t)*d) t := by
    obtain ⟨d,hh,he⟩ := hq t ht
    exact ⟨d,hh,(hs t ht).hasDerivAt.comp t he⟩
  have ha (t) (ht : t ∈ Icc l r) := (hd t ht).choose_spec.2
  have hb : ContinuousOn (D ∘ q) (Icc l r) :=
    fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have hh : DifferentiableOn ℝ (D ∘ q) (interior (Icc l r)) :=
    fun t ht => (ha t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hl := left_mem_Icc.mpr hu
  have hr := right_mem_Icc.mpr hu
  constructor
  · intro hβ he
    have hj := hp.1 hβ he
    have hm : AntitoneOn (D ∘ q) (Icc l r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hb hh
      intro t ht
      obtain ⟨d,hh,he'⟩ := hd t (interior_subset ht)
      rw [he'.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hj _ (interior_subset ht)) hh.le
    exact (hc.1 hβ (hj _ hr)).trans_le (hm hl hr hu)
  intro hβ he
  have hj := hp.2 hβ he
  have hm : MonotoneOn (D ∘ q) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hb hh
    intro t ht
    obtain ⟨d,hh,he'⟩ := hd t (interior_subset ht)
    rw [he'.deriv]
    exact mul_nonneg_of_nonpos_of_nonpos (hj _ (interior_subset ht)) hh.le
  exact (hm hl hr hu).trans_lt (hc.2 hβ (hj _ hr))

lemma Prefix.directed (hc : Prefix D β t) (hz : D t = 0) :
    β*deriv D t < 0 := by
  have h₁ (h : 0 ≤ β) : deriv D t < 0 := lt_of_not_ge fun hh => (hc.1 h hh).ne hz.symm
  have h₂ (h : β ≤ 0) : 0 < deriv D t := lt_of_not_ge fun hh => (hc.2 h hh).ne hz
  rcases lt_trichotomy β 0 with h|h|h
  · exact mul_neg_of_neg_of_pos h (h₂ h.le)
  · exact ((h₁ h.ge).not_ge (h₂ h.le).le).elim
  · exact mul_neg_of_pos_of_neg h (h₁ h.le)

lemma Prefix.decreasing (hu : l ≤ r) (hc : Prefix D β (q r))
    (hs : ∀ t ∈ Icc l r, DifferentiableAt ℝ D (q t))
    (hq : ∀ t ∈ Icc l r, ∃ d < 0, HasDerivAt q d t)
    (hb : ∃ e > 0, β = e*C)
    (hg : ∀ t ∈ Icc l r, deriv R t < 0 ∧ ∃ e < 0, deriv D (q t) = e*(A+C*R t)) :
    Prefix D β (q l) := by
  have hm : StrictAntiOn R (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (differentiableAt_of_deriv_ne_zero
        (hg _ ht).1.ne).continuousAt.continuousWithinAt)
    exact fun _ ht => (hg _ (interior_subset ht)).1
  apply Prefix.at_end hu hc hs hq
  obtain ⟨e,he,rfl⟩ := hb
  have hl := left_mem_Icc.mpr hu
  obtain ⟨d,hd,hh⟩ := (hg l hl).2
  rw [hh]
  constructor
  · intro hp hs' t ht
    obtain ⟨u,hu',hu''⟩ := (hg t ht).2
    rw [hu'']
    apply mul_nonneg_of_nonpos_of_nonpos hu'.le
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (hm.antitoneOn hl ht ht.1)
      (nonneg_of_mul_nonneg_right hp he)) A).trans (nonpos_of_mul_nonneg_right hs' hd)
  intro hp hs' t ht
  obtain ⟨u,hu',hu''⟩ := (hg t ht).2
  rw [hu'']
  apply mul_nonpos_of_nonpos_of_nonneg hu'.le
  exact (nonneg_of_mul_nonpos_right hs' hd).trans
    (add_le_add_right (mul_le_mul_of_nonpos_left (hm.antitoneOn hl ht ht.1)
      (nonpos_of_mul_nonpos_right hp he)) A)

end Peak
end CrossZero.UpperArc
