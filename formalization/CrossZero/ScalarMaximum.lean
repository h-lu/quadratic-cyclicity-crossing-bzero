module

public import CrossZero.Height

@[expose] public section

/-! A maximum principle on a one-dimensional interval with a possibly
degenerate outward endpoint. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal

lemma maximum_slope {f : ℝ → ℝ} {r t a : ℝ} (ht : t ∈ Ioc (0:ℝ) r)
    (hm : IsMaxOn f (Icc 0 r) t) (hd : HasDerivAt f a t) :
    0 ≤ a ∧ (t < r → a ≤ 0) := by
  constructor
  · by_contra! h
    obtain ⟨u,hu,h₁,h₂⟩ := ((Chords.signs_of_deriv_neg hd h).1.and
      ((show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin).and
        ((eventually_gt_nhds ht.1).filter_mono nhdsWithin_le_nhds))).exists
    exact hu.not_ge (hm ⟨h₂.le,h₁.le.trans ht.2⟩)
  · intro hr
    by_contra! h
    obtain ⟨u,hu,h₁,h₂⟩ := ((Chords.signs_of_deriv_pos hd h).2.and
      ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin).and
        ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds))).exists
    exact hu.not_ge (hm ⟨ht.1.le.trans h₁.le,h₂.le⟩)

lemma vanishing_max {f S H : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (Icc 0 r)) (h0 : f 0 = 0) (hs : S r ≤ 0)
    (hd : ∀ t ∈ Ioc (0:ℝ) r, 0 < H t ∧ ∃ a, HasDerivAt f a t ∧ S t*a = H t*f t) :
    ∀ t ∈ Icc (0:ℝ) r, f t = 0 := by
  let g (t) := f t^2
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le)
    (show ContinuousOn g (Icc 0 r) from hc.pow 2)
  have he : f x = 0 := by
    by_contra hn
    have hp := hx.1.lt_of_ne (fun h => hn (h ▸ h0))
    obtain ⟨hk,a,ha,he⟩ := hd x ⟨hp,hx.2⟩
    have hg : HasDerivAt g (a*f x+f x*a) x := by simpa [g,pow_two,Pi.mul_def] using ha.mul ha
    have hv : 0 < S x * (a*f x+f x*a) := by
      have hh : S x * (a*f x+f x*a) = 2*H x*f x^2 := by linear_combination 2*f x*he
      rw [hh]
      exact mul_pos (by positivity) (sq_pos_of_ne_zero hn)
    obtain ⟨h₁,h₂⟩ := maximum_slope ⟨hp,hx.2⟩ hm hg
    have hv' : 0 < S x := pos_of_mul_pos_left hv h₁
    have hh : x < r := hx.2.lt_of_ne (fun e => hv'.not_ge (e.symm ▸ hs))
    exact hv.not_ge (mul_nonpos_of_nonneg_of_nonpos hv'.le (h₂ hh))
  intro t ht
  have hle : f t^2 ≤ f x^2 := hm ht
  rw [he] at hle
  nlinarith

end CrossZero.Horizontal
