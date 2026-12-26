module

public import CrossZero.LimitPolynomial

@[expose] public section

/-! A logarithm of a very small entry speed can lose at most
half the exponent. The bound holds up to a simple or double stop. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c u l t ε : ℝ} {p : Settings} {b : Chart K n}

lemma scalar_ray {g : Point → ℝ} (hg : Differentiable ℝ g) (c : ℝ)
    (hm : 0 < p.m) (hu : 0 < u) :
    HasDerivAt (fun t => g (c,ray p t)) (u⁻¹*dz g (c,ray p u)) u := by
  have hh := (hg (c,ray p u)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const _ c).prodMk (ray_jet hm.le hu))
  rw [show ((0:ℝ),u⁻¹ • Z (ray p u)) = u⁻¹ • ((0:ℝ),Z (ray p u)) by simp,
    map_smul,smul_eq_mul] at hh
  exact hh

namespace Chart
variable (b : Chart K n)

lemma dz_zero (y : BasePoint) : dz b.pi (0,y) = 0 := by
  have hd := ((b.pi_c.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const _ (0:ℝ)).prodMk
      (show HasDerivAt (fun t : ℝ => y+t • Z y) (Z y) 0 by
        simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (Z y)).const_add y)))
  have he : b.pi ∘ (fun t : ℝ => ((0:ℝ),y+t • Z y)) = fun _ => 0 := by ext; simp
  change HasDerivAt (b.pi ∘ (fun t : ℝ => ((0:ℝ),y+t • Z y))) _ 0 at hd
  rw [he] at hd
  simp only [zero_smul,add_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

def Slow (c : ℝ) := ∀ y ∈ K, dz b.pi (c,y) ≤ 1/4

lemma slow (hK : IsCompact K) : ∀ᶠ c in 𝓝 (0:ℝ), b.Slow c := by
  apply hK.eventually_forall_of_forall_eventually
  intro y _
  exact (dz_c b.pi_c).continuous.continuousAt.eventually
    (ge_mem_nhds (by rw [b.dz_zero];norm_num))

def surplus (c : ℝ) (p : Settings) (l t : ℝ) :=
  b.cost c p l t/2-Real.log (b.pi (c,ray p t))

lemma surplus_deriv (hm : 0 < p.m) (hl : 0 < l) (ht : l ≤ t) (ha : allowed b c p l t) :
    HasDerivAt (b.surplus c p l)
      ((b.decay (c,ray p t)/2-dz b.pi (c,ray p t))/b.heightSpeed c p t) t := by
  have h₁ := (hl.trans_le ht).ne'
  have h₂ : b.pi (c,ray p t) ≠ 0 := right_ne_zero_of_mul (ha _ (right_mem_Icc.mpr ht)).ne'
  have hd := scalar_ray (b.pi_c.differentiable (by simp)) c hm (hl.trans_le ht)
  refine (((b.cost_deriv hm.le hl ht ha).div_const 2).sub (hd.log h₂)).congr_deriv ?_
  rw [rate,heightSpeed]
  field_simp

end Chart

lemma Strip.log_loss (s : Strip b c p 1 ε) (hl : l ∈ Ioc (0:ℝ) 1) (ha : allowed b c p l 1)
    (hk : ∀ t ∈ Icc l 1, ray p t ∈ K) (hs : b.Slow c) :
    Real.log (b.pi (c,ray p 1))-Real.log (b.pi (c,ray p l)) ≤ b.cost c p l 1/2 := by
  have hd (t) (ht : t ∈ Icc l 1) := b.surplus_deriv s.ratio hl.1 ht.1 (c := c)
    (fun u hu => ha u (Icc_subset_Icc_right ht.2 hu))
  have h : MonotoneOn (b.surplus c p l) (Icc l 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hd _ ht').deriv]
    exact div_nonneg (by linarith [s.decay t (Icc_subset_Icc_left hl.1.le ht'),hs _ (hk t ht')]) (ha t ht').le
  have hh := h (left_mem_Icc.mpr hl.2) (right_mem_Icc.mpr hl.2) hl.2
  rw [Chart.surplus,Chart.surplus,b.cost_self] at hh
  linarith

end CrossZero.Horizontal
