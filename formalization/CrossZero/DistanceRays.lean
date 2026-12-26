module

public import CrossZero.DistancePolar

@[expose] public section

/-! Each unit direction meets each boundary at precisely the indicated
positive reciprocal radius. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Real

variable {w z : Plane} {u v d : ℝ}

lemma root_sq (hw : unit w) (hd : 0 < d) :
    rootTerm d w ^ 2 = (d*w.2)^2 + d*(1+2*d)*w.1^2 := by
  rw [rootTerm,sq_sqrt (by positivity),A,sq_sqrt (by positivity)]
  unfold unit at hw
  linear_combination -d^2 * hw

lemma arc_factor (hw : unit w) (hd : 0 < d) (hu : 0 < u) :
    (chainY d (w.1/u)-w.2/u) * (2*d*u^2) =
      (u-arcRadius d w)*(u-d*w.2+rootTerm d w) := by
  rw [chainY_eq hd,arcRadius]
  field_simp
  linarith [root_sq hw hd]

lemma arc_ray (hw : unit w) (hd : 0 < d) (hu : 0 < u) :
    (w.2/u ≤ chainY d (w.1/u) ↔ arcRadius d w ≤ u) ∧
      (w.2/u = chainY d (w.1/u) ↔ u = arcRadius d w) := by
  have ha : d*w.2 ≤ rootTerm d w := by
    refine le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) (show 0 ≤ rootTerm d w from sqrt_nonneg _)).mp ?_)
    rw [sq_abs,root_sq hw hd]
    exact le_add_of_nonneg_right (by positivity)
  have hb : 0 < 2*d*u^2 := by positivity
  have hc : 0 < u-d*w.2+rootTerm d w := by linarith
  have he := arc_factor hw hd hu
  have hh := congrArg (fun x : ℝ => 0 ≤ x) he
  have hi := congrArg (fun x : ℝ => x = 0) he
  simp only [mul_nonneg_iff_of_pos_right hb,mul_nonneg_iff_of_pos_right hc,sub_nonneg] at hh
  simp only [mul_eq_zero,hb.ne',hc.ne',or_false,sub_eq_zero] at hi
  exact ⟨iff_of_eq hh,(eq_comm.trans (iff_of_eq hi))⟩

lemma chain_ray (hw : unit w) (hd : 0 < d) (hu : 0 < u) :
    point w u ∈ chain d ↔ u = chainRadius d w := by
  rw [point,plane_chain hd,(bottom_line w hu).1,(bottom_line w hu).2]
  change -w.2 ≤ u ∧ w.2/u ≤ chainY d (w.1/u) ∧
    (u = -w.2 ∨ w.2/u = chainY d (w.1/u)) ↔ _
  rw [(arc_ray hw hd hu).1,(arc_ray hw hd hu).2,max_formula]
  rfl

lemma chain_ne_zero (hd : 0 < d) (hz : poincareEmbed z ∈ chain d) : z ≠ 0 := by
  rintro rfl
  have hh := ((plane_chain hd).mp hz).2.2
  simp [q,chainY_eq hd,hd.ne'] at hh

lemma tri_cover {P : PoincareDisc} (h : P ∈ triangle d) :
    ∃ w : Plane, unit w ∧ P = point w (triRadius d w) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,u,hu,rfl⟩ := polar (sides_ne_zero hz)
  exact ⟨w,hw,by rw [← (tri_ray w d hu).mp hz]; rfl⟩

lemma chain_cover {P : PoincareDisc} (hd : 0 < d) (h : P ∈ chain d) :
    ∃ w : Plane, unit w ∧ P = point w (chainRadius d w) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z, poincareEmbed z ∈ chain d ∧ P = poincareEmbed z := by
    rcases h with ⟨x,hx,hx'⟩|⟨x,hx,hx'⟩
    · exact ⟨_,Or.inl ⟨x,hx,rfl⟩,hx'.symm⟩
    exact ⟨_,Or.inr ⟨x,hx,rfl⟩,hx'.symm⟩
  obtain ⟨w,hw,u,hu,rfl⟩ := polar (chain_ne_zero hd hz)
  exact ⟨w,hw,by rw [← (chain_ray hw hd hu).mp hz]; rfl⟩

lemma tri_meet (hw : unit w) (hd : 0 < d) : point w (triRadius d w) ∈ triangle d :=
  mem_image_of_mem _ ((tri_ray _ _ (tri_pos hw hd)).mpr rfl)

lemma chain_meet (hw : unit w) (hd : 0 < d) : point w (chainRadius d w) ∈ chain d :=
  (chain_ray hw hd (chain_pos hw hd)).mpr rfl

end CrossZero.Distance
