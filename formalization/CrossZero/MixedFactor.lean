module

public import CrossZero.BaseMoments

@[expose] public section

/-! Factoring two exact axes by successive mean-value identities.
The two averaging points may depend on all the coefficients. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed

abbrev Space := ℝ × ℝ × ℝ
abbrev Func := Space → ℝ

def first (F : Func) (x : Space) := fderiv ℝ F x (0,0,1)
def cross (F : Func) (x : Space) := fderiv ℝ (first F) x (0,1,0)
def shrink (x : Space) (r : ℝ × ℝ) : Space := (x.1,r.1*x.2.1,r.2*x.2.2)
def rect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

lemma local_rect {P : Space → Prop} (h : ∀ᶠ x : Space in 𝓝 0, P x) :
    ∀ᶠ x : Space in 𝓝 0, ∀ r ∈ rect, P (shrink x r) := by
  apply (show IsCompact rect from isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro r _
  have hc : ContinuousAt (fun y : Space × (ℝ × ℝ) => shrink y.1 y.2) (0,r) := by
    unfold shrink; fun_prop
  have hz : shrink 0 r = 0 := by ext <;> simp [shrink]
  apply hc.eventually
  change ∀ᶠ y in 𝓝 (shrink 0 r), P y
  rw [hz]
  exact h

variable {F : Func} {x : Space}

def Axes (F : Func) : Prop :=
  ∀ᶠ x : Space in 𝓝 0, ContDiffAt ℝ 2 F x ∧ F (x.1,x.2.1,0) = 0 ∧ F (x.1,0,x.2.2) = 0

lemma first_smooth (h : ContDiffAt ℝ 2 F x) : ContDiffAt ℝ 1 (first F) x :=
  (h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const

lemma cross_cont (h : ContDiffAt ℝ 2 F x) : ContinuousAt (cross F) x :=
  ((first_smooth h).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const

lemma first_eq (h : ContDiffAt ℝ 2 F x) :
    HasDerivAt (fun a => F (x.1,x.2.1,a)) (first F x) x.2.2 := by
  have hd : HasDerivAt (fun a => (x.1,x.2.1,a)) ((0,0,1):Space) x.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  exact (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ hd

lemma Axes.first_zero (h : Axes F) :
    ∀ᶠ x : Space in 𝓝 0, first F (x.1,0,x.2.2) = 0 := by
  have hc : ContinuousAt (fun x : Space => (x.1,(0:ℝ),x.2.2)) 0 := by fun_prop
  filter_upwards [hc.eventually (eventually_eventually_nhds.mpr h)] with x hx
  have hh := first_eq hx.self_of_nhds.1
  have he : (fun a => F (x.1,0,a)) =ᶠ[𝓝 x.2.2] (fun _ => 0) := by
    have ht : ContinuousAt (fun a : ℝ => (x.1, (0:ℝ), a)) x.2.2 := by fun_prop
    exact (ht.eventually hx).mono fun _ h' => h'.2.2
  exact hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

lemma mvt_zero {f d : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (he : f 0 = 0) : ∃ r ∈ Icc (0:ℝ) 1, f 1 = d r := by
  obtain ⟨r,hr,he'⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun t ht => (h t ht).continuousAt.continuousWithinAt) (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact ⟨r,Ioo_subset_Icc_self hr,by simpa [he] using he'.symm⟩

lemma factor_first {r : ℝ}
    (hx : ∀ u ∈ rect, ContDiffAt ℝ 2 F (shrink x u) ∧
      F ((shrink x u).1,(shrink x u).2.1,0) = 0 ∧
      F ((shrink x u).1,0,(shrink x u).2.2) = 0)
    (he : ∀ u ∈ rect, first F ((shrink x u).1,0,(shrink x u).2.2) = 0)
    (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Icc (0:ℝ) 1, first F (shrink x (1,r)) = x.2.1 * cross F (shrink x (t,r)) := by
  have h₃ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => first F (shrink x (u,r))) (x.2.1 * cross F (shrink x (t,r))) t := by
    have hd : HasDerivAt (fun u : ℝ => shrink x (u,r)) (x.2.1 • ((0,1,0):Space)) t := by
      simpa [shrink] using (hasDerivAt_const t x.1).prodMk
        (((hasDerivAt_id' t).mul_const x.2.1).prodMk (hasDerivAt_const t (r*x.2.2)))
    have hv := ((first_smooth (hx (t,r) ⟨ht,hr⟩).1).differentiableAt (by norm_num)).hasFDerivAt
    simpa only [Function.comp_def,map_smul,smul_eq_mul,cross] using hv.comp_hasDerivAt t hd
  obtain ⟨t,ht,hg⟩ := mvt_zero h₃ (by
    simpa [shrink] using he (0,r) ⟨left_mem_Icc.mpr zero_le_one,hr⟩)
  exact ⟨t,ht,hg⟩

lemma Axes.limit (h : Axes F) :
    Tendsto (fun x : Space => first F x / x.2.1) (𝓝[{x | x.2.1 ≠ 0}] 0)
      (𝓝 (cross F 0)) := by
  apply tendsto_def.mpr
  intro S hS
  have he := (cross_cont (F := F) h.self_of_nhds.1).eventually (eventually_mem_set.mpr hS)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  have ha := ((local_rect h).and (local_rect h.first_zero)).and (local_rect he)
  refine ⟨_,ha,?_⟩
  rintro x ⟨⟨⟨hx,hz⟩,hg⟩,hn⟩
  obtain ⟨t,ht,hf⟩ := factor_first hx hz (right_mem_Icc.mpr zero_le_one)
  change x.2.1 ≠ 0 at hn
  change first F x / x.2.1 ∈ S
  rw [show shrink x (1,1) = x by simp [shrink]] at hf
  rw [hf,mul_div_cancel_left₀ _ hn]
  exact hg (t,1) ⟨ht,right_mem_Icc.mpr zero_le_one⟩

lemma Axes.factor (h : Axes F) : ∀ᶠ x : Space in 𝓝 0,
    ∃ r ∈ rect, F x = x.2.2 * x.2.1 * cross F (shrink x r) := by
  filter_upwards [local_rect h,local_rect h.first_zero] with x hx he
  have h₁ (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
    hx (1,r) ⟨right_mem_Icc.mpr zero_le_one,hr⟩
  simp only [shrink,one_mul] at h₁
  have h₂ (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => F (x.1,x.2.1,t*x.2.2))
        (x.2.2 * first F (x.1,x.2.1,r*x.2.2)) r := by
    simpa [Function.comp_def,mul_comm] using (first_eq (h₁ r hr).1).comp r ((hasDerivAt_id' r).mul_const x.2.2)
  obtain ⟨r,hr,hf⟩ := mvt_zero h₂ (by
    simpa only [zero_mul] using (h₁ 0 (left_mem_Icc.mpr zero_le_one)).2.1)
  obtain ⟨t,ht,hg⟩ := factor_first hx he hr
  simp only [shrink,one_mul] at hf hg
  exact ⟨(t,r),⟨ht,hr⟩,by rw [hf,hg,mul_assoc]; rfl⟩

lemma opposite {G : Func} (h : Axes F) (h' : Axes G) (hc : cross F 0 * cross G 0 < 0) :
    ∀ᶠ x : Space in 𝓝 0, x.2.2 ≠ 0 → x.2.1 ≠ 0 → F x * G x < 0 := by
  have hf := cross_cont (F := F) h.self_of_nhds.1
  have hg := cross_cont (F := G) h'.self_of_nhds.1
  have hpair : ∃ U V : Space → Prop, (∀ᶠ x in 𝓝 0, U x) ∧ (∀ᶠ x in 𝓝 0, V x) ∧
      ∀ x y, U x → V y → cross F x * cross G y < 0 := by
    rcases mul_neg_iff.mp hc with ⟨hp,hn⟩|⟨hn,hp⟩
    · exact ⟨_,_,hf.eventually (lt_mem_nhds hp),hg.eventually (gt_mem_nhds hn),
        fun _ _ a b => mul_neg_of_pos_of_neg a b⟩
    exact ⟨_,_,hf.eventually (gt_mem_nhds hn),hg.eventually (lt_mem_nhds hp),
      fun _ _ a b => mul_neg_of_neg_of_pos a b⟩
  obtain ⟨U,V,hU,hV,hi⟩ := hpair
  filter_upwards [h.factor,h'.factor,local_rect hU,local_rect hV] with x h₁ h₂ hu hv ha hb
  obtain ⟨r,hr,he₁⟩ := h₁
  obtain ⟨s,hs,he₂⟩ := h₂
  have hh := hi _ _ (hu _ hr) (hv _ hs)
  rw [he₁,he₂,mul_mul_mul_comm,← sq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (mul_ne_zero ha hb)) hh

end CrossZero.Mixed
