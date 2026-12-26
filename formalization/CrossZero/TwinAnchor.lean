module

public import CrossZero.TwinCut

@[expose] public section

/-! Uniform start value on an ordinary cut. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {n N : ℕ} {v c a k T M s β γ : ℝ} {F : Data → ℝ}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}

lemma mag_c : Continuous mag := by unfold mag coeff tilt;fun_prop

lemma mag_nonneg (x : Data) : 0 ≤ mag x := add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma x₀_dist (x : Data) (hd : |drift x| ≤ mag x) : dist x (Far.x₀ x) ≤ mag x := by
  rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
  simp only [Far.x₀,dist_self,Real.dist_eq,_root_.sub_zero,max_le_iff]
  exact ⟨⟨⟨mag_nonneg _,le_add_of_nonneg_left (abs_nonneg _)⟩,le_add_of_nonneg_right
    (abs_nonneg _)⟩,hd⟩

lemma local_bound (hc : ContDiffAt ℝ 1 F (ref a k β γ T))
    (hb : a = 0 → β = 0) (hf : a = 0 → ∀ x, F (Far.x₀ x) = 0) :
    ∃ L > 0, ∀ᶠ x in 𝓝 (ref a k β γ T), |drift x| ≤ mag x → |F x| ≤ L*mag x := by
  let p := ref a k β γ T
  by_cases ha : a = 0
  · have he : Far.x₀ p = p := by
      unfold p
      specialize hb ha
      subst a β
      rfl
    obtain ⟨L,S,hS,hL⟩ := hc.exists_lipschitzOnWith
    have ht : Tendsto Far.x₀ (𝓝 p) (𝓝 p) := by
      simpa only [he] using (show Continuous Far.x₀ by unfold Far.x₀;fun_prop).tendsto p
    refine ⟨(L:ℝ)+1,by positivity,?_⟩
    filter_upwards [hS,ht.eventually hS] with x hx hx' hd
    have hl := hL.dist_le_mul x hx _ hx'
    rw [hf ha,Real.dist_eq,_root_.sub_zero] at hl
    exact hl.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (x₀_dist x hd)
      dist_nonneg (by positivity))
  · have hm : 0 < mag p := add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr ha)
    let L := (|F p|+1)/mag p
    have hL : 0 < L := by unfold L;positivity
    have hv : |F p| < L*mag p := by rw [show L*mag p = _ from div_mul_cancel₀ _ hm.ne'];linarith
    refine ⟨L,hL,?_⟩
    filter_upwards [hc.continuousAt.abs.eventually_lt (continuousAt_const.mul
      mag_c.continuousAt) hv] with x hx _
    exact hx.le

lemma comparison_rev (f : Side w c v a k T) (g : Side w c v (-a) k T) (hf : f.L = g.L)
    (x : Data) : comparison f g (Z (Far.x₀ x)) = 0 := by
  have h : revZ (Z (Far.x₀ x)) = Z (Far.x₀ x) := by
    simp [Far.x₀,Z,zoomAt,revZ,swap,setting,Settings.flip,Settings.m,Settings.k,Settings.a,
      Settings.b,Settings.g,Settings.δ,tilt,coeff,drift]
  rw [comparison,h]
  simp only [Side.finite,Side.Y,Side.logRate,Side.rate,hf,sub_self]

lemma ordinary_bound (h : BothOrd (bounded a k β γ) s) (hM : Fits M a k)
    (f : Side w c v a k s) (g : Side w c v (-a) k s)
    (hb : a = 0 → β = 0) (hf : a = 0 → f.L = g.L) :
    ∃ L > 0, ∀ᶠ x in 𝓝 (ref a k β γ s), 0 < radius x → |drift x| ≤ mag x →
      |testD c (Z x)| ≤ L*mag x := by
  have ht : Tendsto Z (𝓝 (ref a k β γ s)) (𝓝 ((0:ℝ),bounded a k β γ,s)) :=
    (Z_c (s := 1)).continuous.tendsto _
  have hh : ContDiffAt ℝ 1 (comparison f g) (0,bounded a k β γ,s) :=
    (h.comparison_c f g).of_le (by simp)
  rw [← Z_ref] at hh
  have hc : ContDiffAt ℝ 1 (comparison f g ∘ Z) (ref a k β γ s) :=
    hh.comp _ (f := Z) Z_c.contDiffAt
  obtain ⟨A,hA,ha⟩ := local_bound hc hb (fun ha => comparison_rev f g (hf ha))
  obtain ⟨C,hC,he⟩ := h.estimate hM f g
  refine ⟨C+A,add_pos hC hA,?_⟩
  filter_upwards [ha,ht.eventually he] with x hx hy hr hd
  rw [add_mul]
  have hl := abs_add_le (testD c (Z x)-comparison f g (Z x)) (comparison f g (Z x))
  rw [sub_add_cancel] at hl
  exact hl.trans (add_le_add ((hy hr rfl).2.trans (mul_le_mul_of_nonneg_left hd hC.le)) (hx hd))

lemma cut_bound (h : Touch (bounded a k β γ) T) (hM : Fits M a k)
    (f : Side w c v a k T) (g : Side w c v (-a) k T) (hf : a = 0 → f.L = g.L) :
    ∀ᶠ s in 𝓝[<] T, ∃ L > 0, ∀ᶠ x in 𝓝 (ref a k β γ T), 0 < radius x →
      |drift x| ≤ mag x → |score c x s| ≤ L*mag x := by
  have hb : a = 0 → β = 0 := by
    intro ha
    have h₁ : β = foot a k T - foot (-a) k T := h.1
    rw [h₁,ha,neg_zero,sub_self]
  filter_upwards [f.move.filter_mono nhdsWithin_le_nhds,g.move.filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsLT f.entrance.reg.1] with s hs ht hr
  obtain ⟨F,hF⟩ := hs
  obtain ⟨J,hJ⟩ := ht
  obtain ⟨L,hL,he⟩ := ordinary_bound (h.earlier f.entrance.reg rfl rfl hr) hM F J hb
    (fun ha => hF.trans ((hf ha).trans hJ.symm))
  have hu : Tendsto (fun x => level x s) (𝓝 (ref a k β γ T)) (𝓝 (ref a k β γ s)) :=
    (level_c (s := 1) s).continuous.tendsto _
  exact ⟨L,hL,hu.eventually he⟩

end CrossZero.UpperArc.Twin
