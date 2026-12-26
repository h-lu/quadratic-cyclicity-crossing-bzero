module

public import CrossZero.EnergyOrigin

@[expose] public section

/-! The normalized comparison tends to zero jointly at the
origin and is strictly positive at every positive energy. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
variable {a k e : ℝ}

@[fun_prop] lemma root_continuous' (a k : ℝ) : Continuous (root a k) :=
  root_continuous.comp (f := fun e => ((a,k),e)) (by fun_prop)

lemma S₁_zero_limit (ha : a ≠ 0) (k : ℝ) : Tendsto (S₁ a k) (𝓝[>] 0) (𝓝 0) := by
  let f (e : ℝ) := (a*root (-a) k e*root a k e + root (-a) k e - root a k e) /
      (1+k*root (-a) k e*root a k e) / a
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := first | assumption | simp)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold f
  rw [← S₁_mul_root a k ht,mul_div_cancel_left₀ _ ha]

lemma S₁_nonneg (a k : ℝ) (he : 0 < e) : 0 ≤ S₁ a k e := by
  have hp (t : ℝ) (ht : t ≠ 0) : 0 ≤ S₁ t k e := by
    apply le_of_tendsto (S₁_zero_limit ht k)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)] with u hu hu'
    exact ((S₁_strict t k) hu he hu').le
  by_cases ha : a = 0
  · subst a
    have hc : ContinuousAt (fun t => S₁ t k e) 0 :=
      (S₁_smooth 0 k he 0).continuousAt.comp (f := fun t => ((t,k),e)) (by fun_prop)
    exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _
      (𝓝[>] (0:ℝ)) _) (by filter_upwards [self_mem_nhdsWithin] with t ht;exact hp t (ne_of_gt ht))
  exact hp _ ha

theorem S₁_pos (a k : ℝ) (he : 0 < e) : 0 < S₁ a k e :=
  (S₁_nonneg a k (half_pos he)).trans_lt ((S₁_strict a k) (half_pos he) he (half_lt_self he))

def sNorm (a k e : ℝ) := if 0 < e then S₁ a k e else 0

@[simp] lemma sNorm_zero (a k : ℝ) : sNorm a k 0 = 0 := by simp [sNorm]

lemma sNorm_nonneg (a k e : ℝ) : 0 ≤ sNorm a k e := by
  unfold sNorm
  split
  · exact S₁_nonneg _ _ ‹_›
  · exact le_rfl

lemma sNorm_le (a k e : ℝ) : sNorm a k e ≤
    root (-a) k e*root a k e / (1+k*root (-a) k e*root a k e) := by
  unfold sNorm
  split
  next h =>
    rw [S₁_eq_root a k h,mul_assoc (1-_)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left
      (mul_nonneg (root_nonneg _ _ _) (root_nonneg _ _ _)) (sub_le_self _ (gap_nonneg _ _ h)))
      (roots_pos a k h).le
  next h => simp [root_nonpos _ _ (not_lt.mp h)]

@[fun_prop] theorem sNorm_continuous :
    Continuous (fun x : Plane × ℝ => sNorm x.1.1 x.1.2 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨a,k⟩,e⟩
  rcases lt_trichotomy e 0 with he|rfl|he
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (gt_mem_nhds he)] with x hx
    exact ite_eq_right (not_lt.mpr hx.le)
  · let r (x : Plane × ℝ) := root (-x.1.1) x.1.2 x.2
    let l (x : Plane × ℝ) := root x.1.1 x.1.2 x.2
    have hr : Continuous r := root_continuous.comp
      (f := fun x : Plane × ℝ => ((-x.1.1,x.1.2),x.2)) (by fun_prop)
    have hl : Continuous l := root_continuous
    have hc : ContinuousAt (fun x : Plane × ℝ => r x*l x/(1+x.1.2*r x*l x)) ((a,k),0) := by
      fun_prop (disch := simp [r,l])
    rw [ContinuousAt]
    simp only [sNorm_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto _ _ (𝓝 0) by simpa only [r,l,root_zero,mul_zero,zero_div] using hc.tendsto)
      (fun _ => sNorm_nonneg _ _ _) (fun _ => sNorm_le _ _ _)
  · apply (S₁_smooth a k he 0).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds he)] with x hx
    exact ite_eq_left hx

end CrossZero.UpperArc
