module

public import CrossZero.NegativeData
public import CrossZero.LevelLimit

@[expose] public section

/-! Identification of the limiting curve, with accessibility from
negative energies also at its two saddle endpoints. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Negative
open Levels

variable {d l Q x : ℝ} {z : Plane}
def box (d : ℝ) : Orbit := Icc (-rad d) (rad d) ×ˢ Icc (-1) (top d-1)

lemma box_iff : z ∈ box d ↔ |z.1| ≤ rad d ∧ q z ∈ Icc 0 (top d) := by
  simp only [box,mem_prod,mem_Icc,abs_le,q]
  constructor <;> rintro ⟨hx,hl,hu⟩ <;> exact ⟨hx,by linarith,by linarith⟩

lemma arc_nn (h : small d) (hx : |x| ≤ rad d) : 0 ≤ arc d x := by
  have h₁ := (sq_le_sq₀ (abs_nonneg x) (rad_pos h).le).mpr hx
  rw [sq_abs,rad_sq h,le_div_iff₀ h.1] at h₁
  exact div_nonneg (mul_nonneg (by linarith [h.1]) (by nlinarith)) h.1.le

lemma zero_iff (h : small d) :
    z ∈ cut (box d) (en d) 0 ↔ |z.1| ≤ rad d ∧ (q z = 0 ∨ q z = arc d z.1) := by
  constructor
  · rintro ⟨hz,he⟩
    obtain ⟨hx,hq⟩ := box_iff.mp hz
    refine ⟨hx,?_⟩
    rcases hq.1.eq_or_lt with heq|hp
    · exact .inl heq.symm
    change en d z = 0 at he
    rw [en_eq h,mul_eq_zero,or_iff_right (Real.rpow_pos_of_pos hp d).ne',
      div_eq_zero_iff,or_iff_left (show 1+d ≠ 0 by linarith [h.1]),sub_eq_zero] at he
    exact .inr he
  rintro ⟨hx,hq⟩
  refine ⟨box_iff.mpr ⟨hx,?_⟩,?_⟩
  · rcases hq with he|he
    · rw [he]; exact ⟨le_rfl,by linarith [top_large h]⟩
    rw [he]; exact ⟨arc_nn h hx,arc_le h _⟩
  change en d z = 0
  rw [en_eq h]
  rcases hq with he|he <;> simp [he,Real.zero_rpow h.1.ne']

theorem zero_chain (h : small d) :
    poincareEmbed '' cut (box d) (en d) 0 = chain (d/2) := by
  have ha (x) : (1+2*(d/2)) * (1-d/2*x^2) / (2*(d/2)) = arc d x := by
    rw [mul_div_cancel₀ d (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  simp only [chain,ha]
  ext u
  constructor
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    obtain ⟨hx,hq⟩ := (zero_iff h).mp hz
    change 1+y = 0 ∨ 1+y = arc d x at hq
    rcases hq with h₀|h₁
    · exact .inl ⟨x,abs_le.mp hx,by rw [show y = -1 by linarith]⟩
    exact .inr ⟨x,abs_le.mp hx,by rw [show y = arc d x-1 by linarith]⟩
  rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact ⟨(x,-1),(zero_iff h).mpr ⟨abs_le.mpr hx,.inl (by simp [q])⟩,rfl⟩
  exact ⟨(x,arc d x-1),(zero_iff h).mpr ⟨abs_le.mpr hx,.inr (by simp [q])⟩,rfl⟩

lemma inside (h : small d) (h₁ : 0 < q z) (h₂ : q z < arc d z.1) :
    z ∈ box d ∩ en d ⁻¹' Iio 0 := by
  refine ⟨box_iff.mpr ⟨((arc_pos h).mp (h₁.trans h₂)).le,h₁.le,h₂.le.trans (arc_le h _)⟩,?_⟩
  change en d z < 0
  rw [en_eq h]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos h₁ _)
    (div_neg_of_neg_of_pos (sub_neg.mpr h₂) (by linarith [h.1]))

lemma accessible_at (h : small d) (hx : x ∈ Ioo (-rad d) (rad d)) {r : ℝ}
    (hr : r ∈ Icc 0 (arc d x)) :
    (x,r-1) ∈ closure (box d ∩ en d ⁻¹' Iio 0) := by
  have ha := (arc_pos h).mpr (abs_lt.mpr hx)
  let g := fun t : ℝ => (x,t-1)
  have hg : Continuous g := by unfold g; fun_prop
  have he : g '' Ioo 0 (arc d x) ⊆ box d ∩ en d ⁻¹' Iio 0 := by
    rintro _ ⟨t,ht,rfl⟩
    exact inside h (by simpa [g,q] using ht.1) (by simpa [g,q] using ht.2)
  rw [← closure_Ioo ha.ne] at hr
  exact closure_mono he (image_closure_subset_closure_image hg ⟨r,hr,rfl⟩)

lemma accessible_graph (h : small d) (hx : |x| ≤ rad d) {f : ℝ → ℝ} (hf : Continuous f)
    (hh : ∀ y ∈ Ioo (-rad d) (rad d), f y ∈ Icc 0 (arc d y)) :
    (x,f x-1) ∈ closure (box d ∩ en d ⁻¹' Iio 0) := by
  let g := fun y : ℝ => (y,f y-1)
  have hg : Continuous g := by unfold g; fun_prop
  have he : g '' Ioo (-rad d) (rad d) ⊆ closure (box d ∩ en d ⁻¹' Iio 0) := by
    rintro _ ⟨y,hy,rfl⟩
    exact accessible_at h hy (hh y hy)
  have hx' : x ∈ closure (Ioo (-rad d) (rad d)) := by
    rw [closure_Ioo (by linarith [rad_pos h] : -rad d ≠ rad d)]
    exact abs_le.mp hx
  exact closure_minimal he isClosed_closure (image_closure_subset_closure_image hg ⟨x,hx',rfl⟩)

lemma accessible (h : small d) :
    cut (box d) (en d) 0 ⊆ closure (box d ∩ en d ⁻¹' Iio 0) := by
  rintro ⟨x,y⟩ hz
  obtain ⟨hx,hq⟩ := (zero_iff h).mp hz
  change 1+y = 0 ∨ 1+y = arc d x at hq
  rcases hq with he|he
  · rw [show y = 0-1 by linarith]
    exact accessible_graph h hx (f := fun _ => 0) continuous_const
      (fun _ hu => ⟨le_rfl,((arc_pos h).mpr (abs_lt.mpr hu)).le⟩)
  rw [show y = arc d x-1 by linarith]
  exact accessible_graph h hx (f := arc d) (by unfold arc; fun_prop)
    (fun _ hu => ⟨((arc_pos h).mpr (abs_lt.mpr hu)).le,le_rfl⟩)

end CrossZero.Power.Negative
