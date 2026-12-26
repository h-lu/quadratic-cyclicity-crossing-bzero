module

public import CrossZero.CompactExtension

@[expose] public section

/-! Uniform iteration on a class of continuous sections. This avoids
choosing an auxiliary norm on higher jets. -/
noncomputable section
open Set Metric Filter Topology
namespace CrossZero.Fiber

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

def Lip (A : ℝ) (f : E → F) := ∀ x y, ‖f x-f y‖ ≤ A * ‖x-y‖

lemma Lip.cont {A : ℝ} {f : E → F} (h : Lip A f) : Continuous f := by
  apply (LipschitzWith.of_dist_le_mul (K := A.toNNReal) (f := f) ?_).continuous
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal A) (norm_nonneg _))

lemma Lip.limit {A : ℝ} {g : ℕ → E → F} {f : E → F}
    (hg : ∀ n, Lip A (g n)) (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Lip A f := by
  intro x y
  exact le_of_tendsto ((hl x).sub (hl y)).norm (Eventually.of_forall fun n => hg n x y)

omit [NormedAddCommGroup E] in
theorem iteration [CompleteSpace F] {D : (E → F) → Prop} {T : (E → F) → E → F}
    {ρ C : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) (hC : 0 ≤ C)
    (h0 : D 0) (hb : ∀ x, ‖T 0 x‖ ≤ C)
    (hs : ∀ u, D u → D (T u))
    (hm : ∀ u v, D u → D v → ∀ c ≥ (0:ℝ), (∀ x, ‖u x-v x‖ ≤ c) →
      ∀ x, ‖T u x-T v x‖ ≤ ρ*c)
    (hc : ∀ (g : ℕ → E → F) (f : E → F), (∀ n, D (g n)) →
      TendstoUniformly g f atTop → D f) :
    ∃ f, D f ∧ ∀ x, f x = T f x := by
  let g (n : ℕ) := T^[n] 0
  have he (n : ℕ) : g (n+1) = T (g n) := Function.iterate_succ_apply' _ _ _
  have hg (n) : D (g n) := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [he]; exact hs _ ih
  have hd (n : ℕ) (x : E) : dist (g n x) (g (n+1) x) ≤ C * ρ ^ n := by
    induction n generalizing x with
    | zero =>
      change dist 0 (T 0 x) ≤ C * ρ ^ 0
      simpa using hb x
    | succ n ih =>
      have h := hm _ _ (hg n) (hg (n+1)) (C * ρ ^ n) (by positivity)
        (fun x => by rw [← dist_eq_norm]; exact ih x) x
      rw [← he,← he,← dist_eq_norm] at h
      exact h.trans_eq (by ring)
  have hy (x : E) : CauchySeq (fun n => g n x) :=
    cauchySeq_of_le_geometric ρ C hr (fun n => hd n x)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hy x)
  let a (n : ℕ) := C * ρ ^ n / (1 - ρ)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa using! ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hr).const_mul C).div_const (1-ρ)
  have hpos (n) : 0 ≤ a n := div_nonneg (by positivity) (sub_nonneg.mpr hr.le)
  have hl (n) (x) : dist (g n x) (f x) ≤ a n :=
    dist_le_of_le_geometric_of_tendsto ρ C hr (fun k => hd k x) (hf x) n
  have hu : TendstoUniformly g f atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [ha.eventually_lt_const hε] with n hn x
    rw [dist_comm]
    exact (hl n x).trans_lt hn
  have hh := hc g f hg hu
  refine ⟨f,hh,fun x => ?_⟩
  have ht := (hf x).comp (tendsto_add_atTop_nat 1)
  have hh' (n) : ‖g (n+1) x-T f x‖ ≤ ρ*a n := by
    rw [he]
    exact hm _ _ (hg n) hh (a n) (hpos n) (fun y => by rw [← dist_eq_norm]; exact hl n y) x
  have h := le_of_tendsto_of_tendsto (ht.sub_const (T f x)).norm (ha.const_mul ρ)
    (Eventually.of_forall hh')
  simpa [sub_eq_zero] using h

end CrossZero.Fiber
