module

public import CrossZero.NominalAction

@[expose] public section

/-! One-sided bounds close to the two possible critical values.
For the potentially blocked sign, stop the comparison at u=r/4.
For the other sign it holds all the way to u=1. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c u r l t ε : ℝ} {p : Settings} {b : Chart K n}

lemma low_quadratic (hr : 0 < r) (hu : 0 < u) (hcut : u ≤ r*(1/4))
    (hg : p.g = 1) (hb : p.b ≤ 3) :
    1/8*(u^2+r^2) ≤ quadratic (p.stretch r) u := by
  rw [quadratic,Settings.stretch_g,Settings.stretch_b,hg]
  have hi := mul_le_mul_of_nonneg_right hb (mul_pos hr hu).le
  nlinarith [mul_le_mul_of_nonneg_left hcut hr.le,sq_nonneg u]

lemma nominal_le (hr : 0 < r) (hu : 0 < u) (hg : p.g = 1) (hb : 0 ≤ p.b)
    (hp : 0 < quadratic (p.stretch r) u) :
    r^2/(u*(u^2+r^2)) ≤ pureRate r (p.stretch r) u := by
  unfold pureRate
  refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hu hp) ?_
  apply mul_le_mul_of_nonneg_left _ hu.le
  rw [quadratic,Settings.stretch_g,Settings.stretch_b,hg]
  nlinarith [mul_nonneg (mul_nonneg hr.le hb) hu.le]

lemma nominal_ge (hr : 0 < r) (hu : 0 < u) (hg : p.g = 1) (hb : p.b ≤ 0) :
    u^2+r^2 ≤ quadratic (p.stretch r) u ∧
    pureRate r (p.stretch r) u ≤ r^2/(u*(u^2+r^2)) := by
  have hh : u^2+r^2 ≤ quadratic (p.stretch r) u := by
    rw [quadratic,Settings.stretch_g,Settings.stretch_b,hg]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le hb) hu.le]
  exact ⟨hh,div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hh hu.le)⟩

def Chart.Sandwich (b : Chart K n) (c r : ℝ) (p : Settings) :=
  ∀ u ∈ Ioc (0:ℝ) 1, 1/8*(u^2+r^2) ≤ quadratic (p.stretch r) u →
    |(c*r)^2*b.rate c (p.stretch r) u + (c*r)^2*logRate (p.stretch r) u -
      pureRate r (p.stretch r) u| ≤ 1

lemma Chart.sandwich (b : Chart K n) (hK : IsCompact K) (hc : 0 < c) :
    ∃ d > 0, ∀ (q : Settings) (r : ℝ), 0 < r → q.m ∈ Ioc (0:ℝ) 1 → |q.δ| ≤ d →
      (∀ u ∈ Icc (0:ℝ) 1, ray (q.stretch r) u ∈ K) → b.Sandwich c r q := by
  obtain ⟨C,hC,hb⟩ := b.correction_bound hK c
  refine ⟨1/256/C,by positivity,fun q r hr hm hd hk u hu hq => ?_⟩
  have hδ := (le_div_iff₀ hC).mp hd
  have hh : |(q.stretch r).δ| * C ≤ 1/8/2 := by rw [Settings.stretch_drift];linarith
  have h₁ : 0 < (q.stretch r).m := mul_pos hr hm.1
  have h₂ : (q.stretch r).m ≤ r := mul_le_of_le_one_right hr.le hm.2
  refine (Chart.rate_bound hc (by norm_num : (0:ℝ) < 1/8) hu.1 h₁ h₂ hh
    (hb _ (hk u (Ioc_subset_Icc_self hu))) hq).2.trans ?_
  rw [Settings.stretch_drift]
  linarith

lemma Chart.cost_lower (hs : b.Sandwich c r p) (hr : 0 < r) (hm : 0 < p.m)
    (hg : p.g = 1) (hb : p.b ∈ Icc (0:ℝ) 3)
    (hl : 0 < l) (ht : t ∈ Icc l 1) (hcut : t ≤ r*(1/4))
    (ha : allowed b c (p.stretch r) l 1) :
    reference c r (r*p.m) t-reference c r (r*p.m) l-1 ≤
      (c*r)^2*b.cost c (p.stretch r) l t := by
  let q := p.stretch r
  let f (u : ℝ) := (c*r)^2*b.cost c q l u+u-reference c r q.m u
  have h₀ : 0 < q.m := mul_pos hr hm
  have he : MonotoneOn f (Icc l t) := by
    apply closed_monotone
    intro u hu
    have h₁ := hl.trans_le hu.1
    have h₂ := low_quadratic hr h₁ (hu.2.trans hcut) hg hb.2
    have h₃ := (abs_le.mp (hs u ⟨h₁,hu.2.trans ht.2⟩ h₂)).1
    have h₄ := nominal_le hr h₁ hg hb.1 (lower_pos (by norm_num) h₁ h₂)
    have hd := b.cost_deriv h₀.le hl hu.1 (c := c)
      (fun v hv => ha v (Icc_subset_Icc_right (hu.2.trans ht.2) hv))
    refine ⟨_,(((hd.const_mul ((c*r)^2)).add (hasDerivAt_id' _))).sub
      (reference_deriv c r h₀ h₁),?_⟩
    unfold nominal
    dsimp only [q]
    linarith
  have hh := he (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  dsimp only [f,q,Settings.stretch_m] at hh
  rw [Chart.cost_self] at hh
  linarith [ht.2]

lemma Chart.cost_upper (hs : b.Sandwich c r p) (hr : 0 < r) (hm : 0 < p.m)
    (hg : p.g = 1) (hb : p.b ≤ 0) (hl : l ∈ Ioc (0:ℝ) 1)
    (ha : allowed b c (p.stretch r) l 1) :
    (c*r)^2*b.cost c (p.stretch r) l 1 ≤
      reference c r (r*p.m) 1-reference c r (r*p.m) l+1 := by
  let q := p.stretch r
  let f (u : ℝ) := reference c r q.m u+u-(c*r)^2*b.cost c q l u
  have h₀ : 0 < q.m := mul_pos hr hm
  have he : MonotoneOn f (Icc l 1) := by
    apply closed_monotone
    intro u hu
    have h₁ := hl.1.trans_le hu.1
    have hh := nominal_ge hr h₁ hg hb
    have h₂ : 1/8*(u^2+r^2) ≤ quadratic (p.stretch r) u :=
      le_trans (by nlinarith [sq_nonneg u,sq_nonneg r]) hh.1
    have h₃ := (abs_le.mp (hs u ⟨h₁,hu.2⟩ h₂)).2
    have hd := b.cost_deriv h₀.le hl.1 hu.1 (c := c)
      (fun v hv => ha v (Icc_subset_Icc_right hu.2 hv))
    refine ⟨_,((reference_deriv c r h₀ h₁).add (hasDerivAt_id' _)).sub
      (hd.const_mul ((c*r)^2)),?_⟩
    unfold nominal
    dsimp only [q]
    linarith [hh.2]
  have hh := he (left_mem_Icc.mpr hl.2) (right_mem_Icc.mpr hl.2) hl.2
  dsimp only [f,q,Settings.stretch_m] at hh
  rw [Chart.cost_self] at hh
  linarith [hl.1]

end CrossZero.Horizontal
