module

public import CrossZero.CuspSection

@[expose] public section

/-! The section is analytic jointly in B,k,α. The conjugacy is used
before identifying the cycle through its original shooting height. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Mixed UpperArc Realization Metric
variable {x y : Space} {ε M r : ℝ}

lemma norm_mirror (x : Space) : ‖mirror x‖ = ‖x‖ := by simp [mirror,Prod.norm_def]

lemma bound_open (hx : ‖x‖ < 1/4) (h : bound x.1 x.2.1 x.2.2 = 3) :
    ∀ᶠ y in 𝓝 x, bound y.1 y.2.1 y.2.2 = 3 := by
  have hn : x.2.2 ≠ 0 := n_alpha (p := chosen x 0 0) h
  rcases hn.lt_or_gt with ha|ha
  · have he := positive_open ((norm_mirror x).trans_lt hx)
      ⟨neg_pos.mpr ha,(mirror_bound x).trans h⟩
    filter_upwards [((mirror_smooth (n := 1)).continuous.tendsto x).eventually he] with y hy
    exact (mirror_bound y).symm.trans hy.2
  exact (positive_open hx ⟨ha,h⟩).mono fun _ hi => hi.2

def Data (x y : Space) : Prop :=
  let p := chosen x y.1 y.2.1
  let Q := y.2.2
  Tight p Q ∧ Splits p Q ∧ LocalBranch x y ∧ deriv (deriv (p.D 1)) Q ≠ 0

lemma Data.flip (h : Data x y) : Data (mirror x) (swap y) := by
  let p := chosen x y.1 y.2.1
  let Q := y.2.2
  have ht : Tight p Q := h.1
  have hd : deriv (deriv (p.D 1)) Q ≠ 0 := h.2.2.2
  change Tight (Saddle.rev p) Q ∧ Splits (Saddle.rev p) Q ∧
    LocalBranch (mirror x) (swap y) ∧ deriv (deriv ((Saddle.rev p).D 1)) Q ≠ 0
  refine ⟨?_,(show Splits p Q from h.2.1).flip,h.2.2.1.flip,?_⟩
  · unfold Tight
    rw [base_rev,width,norm_mirror,show (Saddle.rev p).b = -p.b from rfl,
      show (Saddle.rev p).δ = -p.δ from rfl,abs_neg,abs_neg]
    exact ht
  have he : deriv (-p.D 1) = -deriv (p.D 1) := by ext; rw [deriv.neg];rfl
  rw [Saddle.rev_D,he,deriv.neg,neg_ne_zero]
  exact hd

lemma Cutoffs.data (c : Cutoffs ε M) :
    ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
      ∀ y, InRange ε M x y → Data x y := by
  have hd : ∀ᶠ x in 𝓝 (0:Space), Positive x → ∀ y, InRange ε M x y → Data x y := by
    filter_upwards [c.interior] with x hi hx y hy
    exact c.regular _ _ hy.1.le hy.2.1.le ((hi hx).1 y.1 y.2.1) hy.2.2
  filter_upwards [hd,mirror_near.eventually hd] with x hx hm hn y hy
  have hn' : x.2.2 ≠ 0 := n_alpha (p := chosen x 0 0) hn
  rcases hn'.lt_or_gt with ha|ha
  · simpa only [mirror_mirror,swap_swap] using
      (hm ⟨neg_pos.mpr ha,(mirror_bound x).trans hn⟩ _ hy.flip).flip
  exact hx ⟨ha,hn⟩ _ hy

lemma Cutoffs.analytic (c : Cutoffs ε M) (h : ∀ᶠ s in 𝓝[>] (0:ℝ), Unique ε M (anchor s)) :
    ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 → AnalyticAt ℝ (selection ε M) x := by
  filter_upwards [ball_mem_nhds (0:Space) (by norm_num : (0:ℝ) < 1/4),
    eventually_eventually_nhds.mpr (c.both h),c.data] with x hx hu hd hn
  have hy := (hu.self_of_nhds hn).chosen
  obtain ⟨ψ,ha,_,he,_⟩ := hy.localize (hd hn _ hy).2.2.1
  apply ContDiffAt.analyticAt
  apply ha.contDiffAt.congr_of_eventuallyEq
  rw [mem_ball,dist_zero_right] at hx
  filter_upwards [hu,he,bound_open hx hn] with t ht hp hb
  exact ExistsUnique.unique (ht hb) (ht hb).chosen hp

end CrossZero.Cusp
