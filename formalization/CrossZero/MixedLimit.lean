module

public import CrossZero.MixedChart

@[expose] public section

/-! Evaluating the mixed derivative along a single diagonal. The saddle
recedes as S → ∞ while the testing height stays fixed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed
open Melnikov
variable {K D Q S : ℝ}

def diag (S : ℝ) : Space := (-c S,c S,0)

lemma diag_limit : Tendsto diag atTop (𝓝 0) :=
  (show Tendsto (fun S => -c S) atTop (𝓝 0) by simpa using Base.c_limit.neg).prodMk_nhds
    (Base.c_limit.prodMk_nhds tendsto_const_nhds)

lemma diag_perturb (hk : 0 ≤ 1 + 4*(-c S)) (K D a : ℝ) :
    chart K D (-c S,c S,a) = perturb S 1 (-1-c S*K) (c S*D) a := by
  have he := q₀_identity hk
  simp only [chart,perturb,add_neg_cancel,zero_div,mul_one,Prod.mk.injEq]
  exact ⟨trivial,trivial,trivial,by linear_combination -a * he,by ring⟩

lemma mixed_value (hQ : 64 ≤ Q) (K D : ℝ) :
    Tendsto (fun S => scale S Q * J S K D Q) atTop (𝓝 (cross (model K D Q) 0)) := by
  have ht : Tendsto diag atTop (𝓝[{x | x.2.1 ≠ 0}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨diag_limit,(eventually_gt_atTop (1:ℝ)).mono
      fun _ h => (c_pos h).ne'⟩
  refine ((axes hQ K D).limit.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop Q,
    Base.c_limit.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    diag_limit.eventually (axes hQ K D)] with S hu hc hs
  have hm : (fun a => model K D Q ((diag S).1,(diag S).2.1,a)) =
      split S Q 1 (-1-c S*K) (c S*D) := by
    funext a
    exact congrArg (fun p : Params => p.f Q) (diag_perturb (S := S)
      (by linarith [show c S < 1/4 from hc]) K D a)
  have h := first_eq hs.1
  rw [hm] at h
  have he := h.unique (split_variation hQ hu 1 (-1-c S*K) (c S*D))
  change first (model K D Q) (diag S) = scale S Q * A S 1 (-1-c S*K) (c S*D) Q at he
  change first (model K D Q) (diag S) / c S = _
  rw [he,A_eq_J hQ hu.le]
  have hp := c_pos (show 1 < S by linarith)
  field_simp

lemma cross_positive (hQ : 64 ≤ Q) (h : ∀ᶠ S in atTop, J S K D Q ≤ -(1/1024)) :
    0 < cross (model K D Q) 0 := by
  obtain ⟨a,ha,ht⟩ := Base.scale_limit hQ
  refine lt_of_lt_of_le (show 0 < a * (-(1/1024)) by linarith)
    (le_of_tendsto_of_tendsto (ht.mul_const _) (mixed_value hQ K D) ?_)
  filter_upwards [h,eventually_gt_atTop Q] with S hS hu
  exact mul_le_mul_of_nonpos_left hS (scale_neg hQ hu).le

lemma cross_negative (hQ : 64 ≤ Q) (h : ∀ᶠ S in atTop, 1/1024 ≤ J S K D Q) :
    cross (model K D Q) 0 < 0 := by
  obtain ⟨a,ha,ht⟩ := Base.scale_limit hQ
  refine lt_of_le_of_lt (le_of_tendsto_of_tendsto (mixed_value hQ K D) (ht.mul_const _) ?_)
    (show a * (1/1024) < 0 by linarith)
  filter_upwards [h,eventually_gt_atTop Q] with S hS hu
  exact mul_le_mul_of_nonpos_left hS (scale_neg hQ hu).le

theorem test_pair {M : ℝ} (hM : 64 ≤ M) :
    ∃ K D L R : ℝ, M < L ∧ L < R ∧ 0 < D ∧
      ∀ᶠ x : Space in 𝓝 0, x.2.2 ≠ 0 → x.2.1 ≠ 0 →
        model K D M x * model K D L x < 0 ∧ model K D L x * model K D R x < 0 := by
  obtain ⟨K,D,L,R,hl,hr,hd,hs⟩ := three_uniform hM
  have h₁ : 0 < cross (model K D M) 0 :=
    cross_positive hM ((eventually_ge_atTop R).mono fun S h => (hs S h).1)
  have hL := hM.trans hl.le
  have hR := hL.trans hr.le
  have h₂ : cross (model K D L) 0 < 0 :=
    cross_negative hL ((eventually_ge_atTop R).mono fun S h => (hs S h).2.1)
  have h₃ : 0 < cross (model K D R) 0 :=
    cross_positive hR ((eventually_ge_atTop R).mono fun S h => (hs S h).2.2)
  refine ⟨K,D,L,R,hl,hr,hd,?_⟩
  filter_upwards [opposite (axes hM K D) (axes hL K D) (mul_neg_of_pos_of_neg h₁ h₂),
    opposite (axes hL K D) (axes hR K D) (mul_neg_of_neg_of_pos h₂ h₃)] with x hx hx' ha ht
  exact ⟨hx ha ht,hx' ha ht⟩

end CrossZero.Mixed
