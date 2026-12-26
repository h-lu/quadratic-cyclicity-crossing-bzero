module

public import CrossZero.ScaledTest

@[expose] public section

/-! Restrictions imposed by actual passages on the limiting
quadratics. At a large coefficient scale a normalized pair of
passages forces positive B and the discriminant inequality. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
variable {n : ℕ} {K L : Set BasePoint} {b : Chart K n} {d : Chart L n} {c t y z : ℝ}
  {p : Settings} {α : Type*} {F : Filter α} [NeBot F]

lemma Chart.limit_open {r Y : α → ℝ} {q : α → Settings} (hr : Tendsto r F (𝓝 0))
    (hq : Tendsto q F (𝓝 p)) (hy : Tendsto Y F (𝓝 y))
    (h : ∀ᶠ i in F, b.OpenPath c (r i,q i,Y i)) :
    0 ≤ p.m ∧ 0 ≤ y ∧ ∀ t ≥ p.m*y, 0 ≤ quadratic p t := by
  have h₀ : Tendsto (fun i => (q i).m) F (𝓝 p.m) :=
    (show Continuous Settings.m by unfold Settings.m;fun_prop).continuousAt.tendsto.comp hq
  have hm := ge_of_tendsto h₀ (h.mono fun _ hi => hi.2.1.le)
  have hy' := ge_of_tendsto hy (h.mono fun _ hi => hi.2.2.1.le)
  refine ⟨hm,hy',fun t ht => ?_⟩
  have hc : ContinuousAt (quadratic p) t := by unfold quadratic;fun_prop
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi t) hc.tendsto)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have ht' : p.m*y < u := ht.trans_lt hu
  have hu' := (mul_nonneg hm hy').trans_lt ht'
  have hi := (b.test_smooth c 0 (add_pos_of_nonneg_of_pos hm hu').ne').continuousAt.tendsto.comp
    (hr.prodMk_nhds (hq.prodMk_nhds (tendsto_const_nhds (x := u))))
  rw [b.test_zero] at hi
  apply ge_of_tendsto hi
  filter_upwards [h,(h₀.mul hy).eventually (gt_mem_nhds ht'),
    (hr.mul_const u).eventually (gt_mem_nhds (by simp : (0:ℝ)*u < 1))] with i hh h₁ h₂
  exact (b.open_test hh h₁.le h₂.le).le

lemma Chart.large_restrict {r Y Z : α → ℝ} {q : α → Settings} (hr : Tendsto r F (𝓝 0))
    (hq : Tendsto q F (𝓝 p)) (hy : Tendsto Y F (𝓝 y)) (hz : Tendsto Z F (𝓝 z))
    (hl : ∀ᶠ i in F, b.OpenPath c (r i,q i,Y i))
    (hu : ∀ᶠ i in F, d.OpenPath c (r i,(q i).flip,Z i))
    (hm : p.m = 0) : p.b^2 ≤ 4*p.g := by
  have hh : Tendsto (fun i => (q i).flip) F (𝓝 p.flip) :=
    ((Settings.flip_c (n := 1)).continuous.tendsto _).comp hq
  have h₁ := (Chart.limit_open hr hq hy hl).2.2
  have h₂ := (Chart.limit_open hr hh hz hu).2.2
  rw [hm,zero_mul] at h₁
  rw [Settings.flip_m,hm,zero_mul] at h₂
  rcases le_total 0 p.b with h|h
  · have h3 := h₁ (p.b/2) (by linarith)
    unfold quadratic at h3
    nlinarith
  · have h3 := h₂ (-p.b/2) (by linarith)
    rw [quadratic,Settings.flip_b,Settings.flip_g] at h3
    nlinarith

lemma positive_normalization (h : p.b^2 ≤ 4*p.g) (hn : max |p.b| |p.g| = 1) :
    0 < p.g ∧ |p.b/Real.sqrt p.g| ≤ 2 := by
  have hg : 0 < p.g := by
    by_contra! hh
    have he : p.g = 0 := by nlinarith [sq_nonneg p.b]
    have hb : p.b = 0 := by nlinarith
    simp [he,hb] at hn
  refine ⟨hg,?_⟩
  rw [abs_div,abs_of_pos (Real.sqrt_pos_of_pos hg),div_le_iff₀ (Real.sqrt_pos_of_pos hg)]
  nlinarith [sq_abs p.b,Real.sq_sqrt hg.le,Real.sqrt_nonneg p.g]

end CrossZero.Horizontal
