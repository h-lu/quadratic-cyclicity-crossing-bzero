module

public import CrossZero.SkewRegular

@[expose] public section

/-! A graph equation for a time step in which the transported base
point itself depends on the unknown section. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

structure Step (Φ : E × F → E) (G : E × F → F) (c a : ℝ) (n : ℕ) : Prop where
  base : ContDiff ℝ (n+1 : ℕ) Φ
  smooth : ContDiff ℝ (n+1 : ℕ) G
  base_bound : ∀ z, ‖fderiv ℝ Φ z‖ ≤ 2
  contraction : ∀ z, ‖fderiv ℝ G z‖ ≤ a
  value : ∃ M ≥ 0, ∀ z, ‖G z‖ ≤ M
  scale : 0 ≤ c
  coeff : c ≤ a
  gap : 6*a*2^n < 1
  outside : ∃ M : ℝ, ∃ A : E →L[ℝ] E, ∀ z, M < ‖z.1‖ →
    fderiv ℝ Φ z = A.comp (ContinuousLinearMap.fst ℝ E F) ∧ fderiv ℝ G z = 0

def along (Φ : E × F → E) (u : E → F) (x : E) := Φ (x,u x)
def graphOp (Φ : E × F → E) (G : E × F → F) (c : ℝ) (u : E → F) (x : E) :=
  G (x,u x) + c • u (along Φ u x)

variable {n : ℕ} {a c : ℝ} {Φ : E × F → E} {G : E × F → F} {u : E → F}
namespace Step
variable (s : Step Φ G c a n)
include s

lemma nonneg : 0 ≤ a := s.scale.trans s.coeff
lemma small : 6*a < 1 :=
  lt_of_le_of_lt (le_mul_of_one_le_right (mul_nonneg (by norm_num) s.nonneg)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) s.gap

lemma lip_base : Lip 2 Φ := lip_der (s.base.differentiable (by simp)) s.base_bound
lemma lip_G : Lip a G := lip_der (s.smooth.differentiable (by simp)) s.contraction

lemma lip_along (hl : Lip 1 u) : Lip 2 (along Φ u) := by
  have hh := hl.graph
  rw [max_self] at hh
  intro x y
  exact (s.lip_base _ _).trans (mul_le_mul_of_nonneg_left
    ((hh x y).trans_eq (one_mul _)) (by norm_num))

lemma preserves (hl : Lip 1 u) : Lip 1 (graphOp Φ G c u) := by
  have h := s.lip_along hl
  intro x y
  rw [graphOp,graphOp,add_sub_add_comm,← smul_sub]
  have hx := hl.graph x y
  rw [max_self,one_mul] at hx
  have hxy : ‖u (along Φ u x)-u (along Φ u y)‖ ≤ 2*‖x-y‖ := (hl (along Φ u x) (along Φ u y)).trans (by rw [one_mul]; exact h x y)
  refine (norm_add_le _ _).trans ((add_le_add ((s.lip_G _ _).trans
    (mul_le_mul_of_nonneg_left hx s.nonneg)) (show _ ≤ c * (2*‖x-y‖) from ?_)).trans ?_)
  · rw [norm_smul,Real.norm_of_nonneg s.scale]
    exact mul_le_mul_of_nonneg_left hxy s.scale
  · rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [s.small,s.coeff,s.nonneg]) (norm_nonneg _)

lemma contracts {v : E → F} {r : ℝ} (hl : Lip 1 u) (hr : 0 ≤ r)
    (h : ∀ x, ‖u x-v x‖ ≤ r) (x : E) :
    ‖graphOp Φ G c u x-graphOp Φ G c v x‖ ≤ (4*a)*r := by
  have hx : ‖(x,u x)-(x,v x)‖ ≤ r := by simp [Prod.norm_def,h x]
  have hxy : ‖u (along Φ u x)-v (along Φ v x)‖ ≤ 2*r+r := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u (along Φ v x)) _).trans
      (add_le_add ((hl _ _).trans ?_) (h _))
    rw [one_mul]
    exact (s.lip_base _ _).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  rw [graphOp,graphOp,add_sub_add_comm,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg s.scale]
  refine (add_le_add ((s.lip_G _ _).trans (mul_le_mul_of_nonneg_left hx s.nonneg))
    (mul_le_mul_of_nonneg_left hxy s.scale)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right s.coeff hr]

lemma exists_graph [CompleteSpace F] :
    ∃ u, Lip 1 u ∧ (∃ M ≥ 0, ∀ x, ‖u x‖ ≤ M) ∧ ∀ x, u x = graphOp Φ G c u x := by
  obtain ⟨M,hM,hb⟩ := s.value
  let D (v : E → F) := Lip 1 v ∧ (∀ x, ‖v x‖ ≤ 2*M)
  have hm (u) (hu : D u) : D (graphOp Φ G c u) := by
    refine ⟨s.preserves hu.1,fun x => ?_⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg s.scale]
    exact (add_le_add (hb _) (mul_le_mul_of_nonneg_left (hu.2 _) s.scale)).trans
      (by nlinarith [mul_le_mul_of_nonneg_right (show c ≤ 1/2 by linarith [s.coeff,s.small]) hM])
  obtain ⟨u,hu,he⟩ := iteration (D := D) (T := graphOp Φ G c) (ρ := 4*a) (C := M)
    (mul_nonneg (by norm_num) s.nonneg) (by linarith [s.small,s.nonneg]) hM
    ⟨fun x y => by simp,fun x => by simp [hM]⟩
    (fun x => by simpa [graphOp] using hb (x,0)) hm
    (fun _ _ hu _ _ hr h => s.contracts hu.1 hr h)
    (fun g _ hg hk => ⟨Lip.limit (fun n => (hg n).1) hk.tendsto_at,fun x =>
      le_of_tendsto (hk.tendsto_at x).norm (Eventually.of_forall fun n => (hg n).2 x)⟩)
  exact ⟨u,hu.1,⟨2*M,by positivity,hu.2⟩,he⟩
end Step
end CrossZero.Fiber
