module

public import CrossZero.TripleSigns

@[expose] public section

/-! The first two signs use one drift interval. At each end
of this interval a third, arbitrarily late test has the drift sign. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed
open Melnikov
variable {K D Q L R M d ε : ℝ} {x : Space}

structure Tests (M K L d : ℝ) : Prop where
  start : 64 ≤ M
  factor : 1 ≤ K
  next : M < L
  large : 2048*(K+1) < L
  size : 0 < d
  signs : ∀ᶠ x : Space in 𝓝 0, 0 < x.2.2 → 0 < x.2.1 → ∀ u ∈ Icc (-d) d,
    0 < model K u M x ∧ model K u L x < 0

theorem tests (hM : 64 ≤ M) : ∃ K L d : ℝ, Tests M K L d := by
  obtain ⟨K,L,hK,hl,hL,h₁,h₂⟩ := test_heights hM
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min h₁ (neg_pos.mpr h₂))
  have hs : ∀ᶠ z in 𝓝 ((0:Space),(0:ℝ)), 0 < z.1.2.2 → 0 < z.1.2.1 →
      0 < model K z.2 M z.1 ∧ model K z.2 L z.1 < 0 := by
    filter_upwards [model_close hM K hε,model_close (hM.trans hl.le) K hε,
      continuousAt_fst.eventually (model_factor hM K 0 (lt_mem_nhds (lt_min_iff.mp he).1)),
      continuousAt_fst.eventually (model_factor (hM.trans hl.le) K 0
        (gt_mem_nhds (lt_neg.mp (lt_min_iff.mp he).2)))] with z hi hj hm hn ha hg
    obtain ⟨a,ha',he'⟩ := hm
    obtain ⟨b,hb',hf⟩ := hn
    have hp := mul_pos ha hg
    constructor
    · have hh := (abs_lt.mp (hi ha hg)).1
      linarith only [hh,he',mul_lt_mul_of_pos_left (show ε < a from ha') hp]
    have hh := (abs_lt.mp (hj ha hg)).2
    linarith only [hh,hf,mul_lt_mul_of_pos_left (show b < -ε from hb') hp]
  rw [nhds_prod_eq] at hs
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hs
  obtain ⟨d,hd,hv⟩ := (nhds_basis_Icc_pos (0:ℝ)).mem_iff.mp hV
  rw [zero_sub,zero_add] at hv
  refine ⟨K,L,d,hM,hK,hl,hL,hd,?_⟩
  filter_upwards [hU] with x hx ha hg u hu
  exact h (a := (x,u)) ⟨hx,hv hu⟩ ha hg

namespace Tests
variable (t : Tests M K L d)
include t

lemma late : ∀ᶠ R in atTop, L < R ∧
    ∀ᶠ x : Space in 𝓝 0, 0 < x.2.2 → 0 < x.2.1 →
      model K (-d) R x < 0 ∧ 0 < model K d R x := by
  filter_upwards [eventually_gt_atTop L,high_negative t.size] with R hr hs
  have hR := t.start.trans (t.next.trans hr).le
  have h₁ : cross (model K (-d) R) 0 < 0 := by
    apply cross_negative hR
    filter_upwards [eventually_ge_atTop R] with S hS
    rw [J_eq (by linarith)]
    linarith [mass_uniform hR hS,
      second_dominates hR hS (show 0 ≤ K+1 by linarith [t.factor]) (t.large.trans hr),
      mul_nonneg t.size.le (inverse_nonneg hR hS)]
  have h₂ : 0 < cross (model K d R) 0 := by
    apply cross_positive hR
    filter_upwards [eventually_ge_atTop R] with S hS
    rw [J_eq (by linarith)]
    have h₃ : 1/1024 ≤ K*mass S R := (mass_uniform hR hS).trans
      (le_mul_of_one_le_left (by linarith [mass_uniform hR hS]) t.factor)
    linarith [hs S hS]
  refine ⟨hr,?_⟩
  filter_upwards [model_factor hR K (-d) (gt_mem_nhds h₁),
    model_factor hR K d (lt_mem_nhds h₂)] with x hn hp ha hg
  obtain ⟨a,ha',he⟩ := hn
  obtain ⟨b,hb',hf⟩ := hp
  exact ⟨he.trans_lt (mul_neg_of_pos_of_neg (mul_pos ha hg) ha'),
    hf.trans_gt (mul_pos (mul_pos ha hg) hb')⟩

end Tests
end CrossZero.Mixed
