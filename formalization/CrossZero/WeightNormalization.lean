module

public import CrossZero.WeightComparison

@[expose] public section

/-! The normalizing value at the outlet is strictly positive near
the limiting parameters. The forcing on (1,2] makes this possible
without a boundary condition for the invariant graph. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal

variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c a k M ε : ℝ} {p : Settings}

lemma Chart.limit_speed (b : Chart K n) (hc : 0 < c) {u : ℝ} (hu : 0 < u) (a k : ℝ) :
    0 < b.heightSpeed c (atLimit a k) u := by
  rw [Chart.heightSpeed,Chart.pi,pi_factor b.A c (ray_physical (atLimit a k) u)
    (show (atLimit a k).m+u ≠ 0 by simpa using hu.ne')]
  simp only [polynomial,ray,atLimit,Settings.b,Settings.δ,Settings.g,zero_mul,
    _root_.sub_zero,add_zero,mul_zero]
  positivity

lemma ray_two (hM : 1 ≤ M) (hp : ‖atLimit a k‖ ≤ M) {u : ℝ}
    (hu : u ∈ Icc (1:ℝ) 2) : ray (atLimit a k) u ∈ outer M := by
  rw [outer,mem_closedBall_zero_iff,Prod.norm_def]
  have h : 0 < u := zero_lt_one.trans_le hu.1
  refine max_le (hp.trans (by linarith)) ?_
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖u‖ ≤ _
    rw [Real.norm_of_nonneg h.le]
    linarith [hu.2]
  · simp [ray];linarith

namespace Weight
variable (w : Weight b N)

def normValue (c : ℝ) (p : Settings) := w.product c p 1

lemma norm_c (c : ℝ) (hp : p.m+1 ≠ 0) :
    ContDiffAt ℝ (n+2:ℕ) (w.normValue c) p :=
  contDiffAt_const.mul (w.smooth.contDiffAt.comp p (f := fun z => (c,ray z 1))
    (contDiffAt_const.prodMk (ray_c hp)))

lemma norm_positive (hc : 0 < c) (he : w.Equation c)
    (hk : ∀ u ∈ Icc (1:ℝ) 2, ray (atLimit a k) u ∈ K) :
    0 < w.normValue c (atLimit a k) := by
  have ha : allowed b c (atLimit a k) 1 2 := fun u hu =>
    b.limit_speed hc (zero_lt_one.trans_le hu.1) _ _
  have h := w.comparison he (show 0 ≤ (atLimit a k).m from le_rfl) zero_lt_one
    (by norm_num : (1:ℝ) ≤ 2) ha hk
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (w.positive_at_two c _)) h.1

structure Valid (c : ℝ) (p : Settings) (ε : ℝ) : Prop where
  ready : Ready b c p ε
  transport : w.Equation c
  box : ∀ t ∈ Icc (0:ℝ) 1, ray p t ∈ K
  pos : 0 < w.normValue c p

lemma valid {b : Chart (outer M) n} (w : Weight b N) (hn : 0 < n)
    (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), Exit b c (atLimit a k) ∧ 0 < w.normValue c (atLimit a k) ∧
      ∃ ε > 0, ∀ᶠ p in 𝓝 (atLimit a k), 0 < p.m → w.Valid c p ε := by
  filter_upwards [ready b hn hM hp,w.law.filter_mono nhdsWithin_le_nhds] with c hr he
  obtain ⟨he',ε,hε,h⟩ := hr
  have hv := w.norm_positive he'.scale he (fun u hu => ray_two hM hp.le hu)
  refine ⟨he',hv,ε,hε,?_⟩
  have hi := (w.norm_c c (p := atLimit a k) (by simp)).continuousAt
  filter_upwards [h,continuousAt_id.norm.eventually (gt_mem_nhds hp),
    hi.eventually (lt_mem_nhds hv)] with p hr' hp' hn' hm
  exact ⟨hr' hm,he,fun t ht => interior_subset (inner M (ray_inner hM hp'.le hm ht)),hn'⟩

end Weight
end CrossZero.Horizontal
