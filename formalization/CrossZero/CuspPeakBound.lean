module

public import CrossZero.CuspCompare

@[expose] public section

/-! At a stationary point the transient term controls the product
of the two reciprocals. Even a common stop does not amplify the
logarithmic time term in the parameter derivative. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {K : Set BasePoint} {N J : ℕ} {b : Chart K (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

lemma square_small {u : ι → ℝ} (h : Tendsto (fun i => u i ^ 2) F (𝓝 0)) :
    Tendsto u F (𝓝 0) := by
  have h' := h.sqrt
  rw [Real.sqrt_zero] at h'
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (h'.congr fun _ =>
    (Real.sqrt_sq_eq_abs _).trans (Real.norm_eq_abs _).symm)

lemma log_product [NeBot F] (h : Ratios F Z ρ p 1 r)
    {f : Shot w c v p.a J} {g : Shot w c v (-p.a) J} (hm : Match f g)
    (hp : ∀ᶠ i in F, 0 < (Z i).2.2)
    (hn : ∀ᶠ i in F, numerator f g (Z i) = 0) :
    Tendsto (fun i => scaleD c (Z i)*(g.reduced (revZ (Z i))*f.reduced (Z i))*
      (Real.log (Z i).2.2)^2) F (𝓝 0) := by
  obtain ⟨_,ht⟩ := h.transient_ratio hm hp
  have hg := h.gapZ_limit f g
  have hG := mul_pos one_pos (add_pos (pos_pos p.a) (pos_pos (-p.a)))
  have hs := ((ht.neg.div hg hG.ne').mul
    ((root_log h.lim.snd_nhds.snd_nhds hp).pow 2))
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at hs
  refine hs.congr' ?_
  filter_upwards [hn,hp,h.positive,hg.eventually (lt_mem_nhds hG)]
    with i hi h₁ h₂ h₃
  have h₄ := (div_pos_iff_of_pos_right h₂).mp h₃
  rw [transient_identity] at hi
  rw [Pi.div_apply,mul_pow,Real.sq_sqrt h₁.le]
  rw [eq_neg_of_add_eq_zero_left hi]
  field_simp

lemma weighted_log [NeBot F] (h : Ratios F Z ρ p 1 r)
    {f : Shot w c v p.a J} {g : Shot w c v (-p.a) J} (hm : Match f g)
    (hp : ∀ᶠ i in F, 0 < (Z i).2.2)
    (hb : ∀ᶠ i in F, 0 < (Z i).1 ∧ Both f g (zoom (Z i)))
    (hn : ∀ᶠ i in F, numerator f g (Z i) = 0) :
    Tendsto (fun i => least w c v f.L g.L (Z i)*scaleD c (Z i)*Real.log (Z i).2.2)
      F (𝓝 0) := by
  have hd := ((scaleD_c (s := 1) c).continuous.tendsto _).comp h.lim
  have he := hd.mul (log_product h hm hp hn)
  rw [mul_zero] at he
  apply square_small
  refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ he
  filter_upwards [hb] with i hi
  have hl := f.reduced_pos hi.1 hi.2.left
  have hr := g.reduced_pos (z := revZ (Z i)) hi.1 (by rw [revZ_zoom];exact hi.2.right)
  have hs : (least w c v f.L g.L (Z i))^2 ≤ g.reduced (revZ (Z i))*f.reduced (Z i) :=
    (sq _).trans_le (mul_le_mul (min_le_right ..) (min_le_left ..)
      (le_min hl.le hr.le) hr.le)
  simp only [Function.comp_apply]
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    (sq_nonneg _)).trans_eq (by ring)

end CrossZero.Cusp
