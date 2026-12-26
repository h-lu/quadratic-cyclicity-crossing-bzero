module

public import CrossZero.EnergyRatio

@[expose] public section

/-! Continuity through zero energy in the reciprocal coordinate. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
variable {a k e d : ℝ}

lemma root_nonpos (a k : ℝ) (he : e ≤ 0) : root a k e = 0 := by
  rw [root,dite_eq_right (not_lt.mpr he)]

@[simp] lemma root_zero (a k : ℝ) : root a k 0 = 0 := root_nonpos a k le_rfl

lemma root_nonneg (a k e : ℝ) : 0 ≤ root a k e := by
  rcases le_or_gt e 0 with h|h
  · exact (root_nonpos a k h).ge
  · exact (root_pos _ _ h).le

lemma root_mono (a k : ℝ) : Monotone (root a k) := by
  intro d e h
  rcases le_or_gt d 0 with hd|hd
  · rw [root_nonpos a k hd]
    exact root_nonneg _ _ _
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (root_order a k hd h).le

lemma root_small (a k : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : Plane × ℝ in 𝓝 ((a,k),0), root x.1.1 x.1.2 x.2 < t := by
  let s := min t (root a k 1)
  have hs : 0 < s := lt_min ht (root_pos _ _ one_pos)
  have hc := (root_spec a k one_pos).1.below (show s ∈ Icc 0 (root a k 1) from
    ⟨hs.le,min_le_right _ _⟩)
  have hi := hc.mono (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  rw [I_zero] at hi
  have h₀ : ContinuousAt (fun x : Plane × ℝ => (x.1,s)) ((a,k),0) := by fun_prop
  have h₁ : ContinuousAt (fun x : Plane × ℝ => I x.1.1 x.1.2 s) ((a,k),0) :=
    (hc.I_c 0).continuousAt.comp_of_eq (f := fun x : Plane × ℝ => (x.1,s)) h₀ rfl
  filter_upwards [h₀.eventually (hc.near hs),continuousAt_snd.eventually_lt h₁ hi] with x hx he
  rcases le_or_gt x.2 0 with h|h
  · rw [root_nonpos _ _ h]
    exact ht
  obtain ⟨hu,hv⟩ := root_spec x.1.1 x.1.2 h
  refine lt_of_lt_of_le ?_ (min_le_left t (root a k 1))
  by_contra! hn
  exact he.not_ge ((hu.mono.monotoneOn ⟨hs.le,hn⟩ (right_mem_Icc.mpr hu.1) hn).trans_eq hv)

@[fun_prop] theorem root_continuous :
    Continuous (fun x : Plane × ℝ => root x.1.1 x.1.2 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨a,k⟩,e⟩
  rcases lt_trichotomy e 0 with he|rfl|he
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (gt_mem_nhds he)] with x hx
    exact root_nonpos _ _ hx.le
  · rw [ContinuousAt]
    simp only [root_zero]
    exact tendsto_order.mpr ⟨fun t ht => Eventually.of_forall
      (fun x => ht.trans_le (root_nonneg x.1.1 x.1.2 x.2)),fun _ ht => root_small a k ht⟩
  · exact (root_c a k he 0).continuousAt

lemma roots_pos (a k : ℝ) (he : 0 < e) :
    0 < 1+k*root (-a) k e*root a k e := by
  have h := mul_pos (product_pos a k he) (mul_pos (root_pos (-a) k he) (root_pos a k he))
  unfold atEnergy at h
  rwa [add_mul,mul_mul_mul_comm (1/_),one_div_mul_cancel (root_pos _ _ he).ne',
    one_div_mul_cancel (root_pos _ _ he).ne',one_mul,add_comm,← mul_assoc] at h

lemma S₁_eq_root (a k : ℝ) (he : 0 < e) :
    S₁ a k e = (1-gap a k e)*root (-a) k e*root a k e / (1+k*root (-a) k e*root a k e) := by
  have h := product_pos a k he
  have h' := roots_pos a k he
  rw [S₁,div_eq_div_iff h.ne' h'.ne']
  unfold atEnergy
  have hl := root_pos a k he
  have hr := root_pos (-a) k he
  field_simp
  ring

lemma S₁_mul_root (a k : ℝ) (he : 0 < e) :
    a*S₁ a k e = (a*root (-a) k e*root a k e + root (-a) k e - root a k e) /
      (1+k*root (-a) k e*root a k e) := by
  rw [S₁_mul,div_eq_div_iff (product_pos a k he).ne' (roots_pos a k he).ne']
  unfold atEnergy
  have hl := root_pos a k he
  have hr := root_pos (-a) k he
  field_simp
  ring

end CrossZero.UpperArc
