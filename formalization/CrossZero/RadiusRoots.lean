module

public import CrossZero.RadiusResidual

@[expose] public section

/-! Recovering the radii from their squared lengths on D > 0. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius
open Asymptotics

lemma sqrt_order {g e : ℝ → ℝ} {j : ℝ → Space}
    (hg : Continuous g) (hp : 0 < g 0) (he : Continuous e)
    (hs : ∀ d, (jetRadius j d)^2 - (d*g d)^2 = d^5*e d) :
    (fun d => jetRadius j d-d*g d) =O[𝓝[>] 0] (fun d : ℝ => d^4) := by
  let c := g 0/2
  have hc : 0 < c := half_pos hp
  apply IsBigO.of_bound ((|e 0|+1)/c)
  filter_upwards [self_mem_nhdsWithin,((hg.tendsto 0).eventually
    (lt_mem_nhds (half_lt_self hp))).filter_mono nhdsWithin_le_nhds,
    ((he.abs.tendsto 0).eventually (gt_mem_nhds (lt_add_one |e 0|))).filter_mono
      nhdsWithin_le_nhds] with d hd h₁ h₂
  change 0 < d at hd
  have h₃ : d*c ≤ jetRadius j d + d*g d :=
    (mul_le_mul_of_nonneg_left h₁.le hd.le).trans (le_add_of_nonneg_left (norm_nonneg _))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < d^4)]
  apply le_of_mul_le_mul_right _ (mul_pos hd hc)
  calc
    _ ≤ |jetRadius j d - d*g d| * (jetRadius j d + d*g d) := by gcongr
    _ = |(jetRadius j d)^2 - (d*g d)^2| := by
      rw [sq_sub_sq,abs_mul,abs_of_pos ((mul_pos hd hc).trans_le h₃),mul_comm]
    _ = d^5* |e d| := by rw [hs,abs_mul,abs_of_pos (by positivity : 0 < d^5)]
    _ ≤ d^5*(|e 0|+1) := by gcongr
    _ = _ := by field_simp

lemma fixed_length (d : ℝ) :
    (jetRadius fixedJet d)^2 - (d*(1-3/2*d^2))^2 = d^5*(4+43*d/4) := by
  rw [jetRadius,fieldOf,dist_square]
  simp [fixedJet,square,dot,z₀,Z.p,Z.l,Z.v,Z.r,Z.t]
  ring

lemma free_length (d : ℝ) :
    (jetRadius freeJet d)^2 - (d*((1-3*d^2/16)/Real.sqrt 2))^2 = d^5*(1/8+95*d/512) := by
  rw [jetRadius,fieldOf,dist_square,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp [freeJet,square,dot,z₀,Z.p,Z.l,Z.v,Z.r,Z.t]
  ring

theorem fixed_expansion :
    (fun d => Rfix d-(d-3/2*d^3)) =O[𝓝[>] 0] (fun d : ℝ => d^4) := by
  have h := sqrt_order (j := fixedJet) (g := fun d => 1-3/2*d^2) (e := fun d => 4+43*d/4)
    (by fun_prop) (by norm_num) (by fun_prop) fixed_length
  apply ((fixed_order.mono nhdsWithin_le_nhds).add h).congr' _ EventuallyEq.rfl
  exact Eventually.of_forall fun d => by ring

theorem free_expansion :
    (fun d => Rall d-d/Real.sqrt 2*(1-3/16*d^2)) =O[𝓝[>] 0] (fun d : ℝ => d^4) := by
  have h := sqrt_order (j := freeJet) (g := fun d => (1-3*d^2/16)/Real.sqrt 2)
    (e := fun d => 1/8+95*d/512) (by fun_prop) (by norm_num) (by fun_prop) free_length
  apply ((free_order.mono nhdsWithin_le_nhds).add h).congr' _ EventuallyEq.rfl
  exact Eventually.of_forall fun d => by ring

theorem free_relative :
    (fun d => Rall d/(d/Real.sqrt 2)-(1-3/16*d^2)) =O[𝓝[>] 0] (fun d : ℝ => d^3) := by
  obtain ⟨K,hK⟩ := isBigO_iff.mp free_expansion
  refine IsBigO.of_bound (K*Real.sqrt 2) ?_
  filter_upwards [self_mem_nhdsWithin,hK] with d hd he
  change 0 < d at hd
  have hp : 0 < d/Real.sqrt 2 := by positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < d^3)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < d^4)] at he
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne',
    mul_comm (1-3/16*d^2)]
  convert he using 1
  field_simp

end CrossZero.Radius
