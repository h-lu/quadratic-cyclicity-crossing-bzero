module

public import CrossZero.DistanceTriangle

@[expose] public section

/-! Identifying all three edges under the fixed diagonal change. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius Power.Upper.Triangle

variable {d U : ℝ} {z : Plane}

lemma outline_iff (hu : 2 < U) :
    z ∈ outline U ↔ 0 ≤ q z ∧ |z.1| ≤ slopeLine U (q z) ∧
      (q z = 0 ∨ |z.1| = slopeLine U (q z)) := by
  constructor
  · exact fun hz => ⟨(box_iff.mp hz.1).2.1,in_outline hz,hz.2⟩
  rintro ⟨hh,he,hz⟩
  have hp : 0 < U := by linarith
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have ht : 0 ≤ 1-q z/U := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans he) hs
  exact ⟨box_iff.mpr ⟨he.trans (mul_le_of_le_one_right hs.le
    (sub_le_self _ (div_nonneg hh hp.le))),hh,(div_le_one hp).mp (sub_nonneg.mp ht)⟩,hz⟩

lemma hor_mul (hd : 0 < d) :
    hor (axes d) = Real.sqrt (height d-2)/(1+d) * A d := by
  have ha := axes_good hd
  have hh : 0 < hor (axes d) := Real.sqrt_pos.mpr (div_pos ha.1 ha.2.1)
  rw [height_sub hd,A,← sq_eq_sq₀ hh.le (by positivity),mul_pow,div_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hq := ha.hor_sq
  rw [axes_C] at hq
  change (1+d)*hor (axes d)^2 = 1 at hq
  field_simp
  linarith

lemma edge_identity (hd : 0 < d) (z : Plane) :
    |(stretch d z).1| - slopeLine (height d) (q (stretch d z)) =
      Real.sqrt (height d-2)/(1+d) * (edge d z-1) := by
  have ha := axes_good hd
  have hh : 0 < hor (axes d) := Real.sqrt_pos.mpr (div_pos ha.1 ha.2.1)
  rw [stretch_apply hd]
  simp only [abs_mul,abs_of_pos hh]
  rw [hor_mul hd,edge,slopeLine,ver,axes_C,axes_L,height]
  simp only [q,neg_neg,add_sub_cancel]
  field_simp
  ring

lemma stretch_outline (hd : 0 < d) (z : Plane) :
    stretch d z ∈ outline (height d) ↔ z ∈ sides d := by
  have hs := height_large hd
  have hv := (axes_good hd).ver_pos
  have hp := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hs)) (show 0 < 1+d by positivity)
  have he : q (stretch d z) = ver (axes d)*q z := by
    rw [stretch_apply hd]
    simp [q]
  have hb : Real.sqrt (height d-2)/(1+d) * (edge d z-1) ≤ 0 ↔ edge d z-1 ≤ 0 := by
    constructor
    · intro hn
      exact le_of_not_gt (fun he' => hn.not_gt (mul_pos hp he'))
    exact mul_nonpos_of_nonneg_of_nonpos hp.le
  rw [outline_iff hs,← sub_nonpos (a := |(stretch d z).1|),
    ← sub_eq_zero (a := |(stretch d z).1|),edge_identity hd,he,
    mul_nonneg_iff_of_pos_left hv,hb,sub_nonpos,mul_eq_zero,
    mul_eq_zero,or_iff_right hv.ne',or_iff_right hp.ne',sub_eq_zero]
  rfl

lemma image_picture (hd : 0 < d) :
    poincareAction (stretch d).symm '' picture (height d) = triangle d := by
  rw [picture,image_image,triangle]
  have he : (stretch d).symm '' outline (height d) = sides d := by
    ext z
    rw [← stretch_outline hd]
    exact (stretch d).symm.toEquiv.image_eq_preimage_symm _ ▸ Iff.rfl
  rw [← he,image_image]
  simp only [poincareAction_poincareEmbed]

theorem fixed_triangle :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ ε > (0:ℝ), ∀ P : QuadField → Prop,
      (∀ᶠ Y in 𝓝 (Zfield d), P Y) → ∃ Y : QuadField, P Y ∧ Realizes Y (triangle d) 3 ε := by
  filter_upwards [self_mem_nhdsWithin,height_limit.eventually three] with d hd hh ε he P hp
  obtain ⟨δ,hδ,hc⟩ := affine_close (stretch d) he
  have hP : ∀ᶠ p in 𝓝 (centre (height d)), P (pull (axes d) p) := by
    rw [centre_eq hd]
    have hm := (pull_cont (axes d)).tendsto (coeff d (axes d))
    rw [sym_pull (axes_good hd)] at hm
    exact hm.eventually hp
  obtain ⟨p,hp',hr⟩ := hh _ hδ _ hP
  obtain ⟨c,hc',hx⟩ := push_pull hd p
  rw [← hx] at hr
  refine ⟨_,hp',?_⟩
  rw [← image_picture hd]
  exact hc _ _ _ hc' ((outline_nonempty (height_large hd)).image _) hr

end CrossZero.Distance
