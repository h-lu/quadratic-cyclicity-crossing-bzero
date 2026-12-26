module

public import CrossZero.MixedFactor
public import CrossZero.LVClosure

@[expose] public section

/-! Centred coordinates for the prescribed coefficients. The second
coordinate vanishes exactly on B = Bstar(k), and equals -k at B = 0. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed

def gain (k : ℝ) := (1+2*(k*q₀ k))/q₀ k
def gap (B k : ℝ) := B*gain k-k

def chart (K D : ℝ) (x : Space) : Params :=
  ((x.2.1+x.1)/gain x.1,x.1,x.2.2,
    -x.2.2*q₀ x.1 + x.2.2*x.2.1*((q₀ x.1)^2-K),x.2.2*x.2.1*D)

def model (K D Q : ℝ) (x : Space) := (chart K D x).f Q

variable {K D Q k B : ℝ}

lemma gain_zero : gain 0 = 1 := by norm_num [gain,q₀]

lemma gain_smooth : ContDiffAt ℝ (⊤ : ℕ∞) gain 0 := by
  unfold gain q₀
  fun_prop (disch := norm_num)

lemma gain_positive : ∀ᶠ k in 𝓝 (0:ℝ), 0 < gain k :=
  gain_smooth.continuousAt.eventually (lt_mem_nhds (show 0 < gain 0 by rw [gain_zero]; norm_num))

lemma star_mul (hk : 0 < 1+4*k) : Bstar k * gain k = k := by
  unfold gain
  rw [← mul_div_assoc,Bstar_identity hk,mul_div_cancel_right₀ _ (q₀_pos k).ne']

lemma gap_ne (hk : 0 < 1+4*k) (hg : 0 < gain k) (hb : B ≠ Bstar k) : gap B k ≠ 0 := by
  unfold gap
  rw [sub_ne_zero]
  exact fun h => hb (mul_right_cancel₀ hg.ne' (h.trans (star_mul hk).symm))

lemma chart_zero (K D : ℝ) : chart K D 0 = 0 := by
  ext <;> simp [chart]

lemma chart_smooth (K D : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (chart K D) 0 := by
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Space => gain x.1) 0 :=
    gain_smooth.comp (f := Prod.fst) (0:Space) contDiffAt_fst
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Space => q₀ x.1) 0 := by
    unfold q₀
    fun_prop (disch := norm_num)
  unfold chart
  fun_prop (disch := simp [gain_zero])

lemma model_smooth (hQ : 64 ≤ Q) (K D : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (model K D Q) 0 := by
  have ht : (chart K D 0).openTurn Q := by rw [chart_zero]; exact Melnikov.Base.open_zero hQ
  exact ht.f_joint_smooth.comp (f := fun x => (chart K D x,Q)) 0
    ((chart_smooth K D).prodMk contDiffAt_const)

lemma first_axis (hQ : 64 ≤ Q) (K D : ℝ) :
    ∀ᶠ x : Space in 𝓝 0, model K D Q (x.1,x.2.1,0) = 0 := by
  have hc : Tendsto (fun x : Space => chart K D (x.1,x.2.1,0)) (𝓝 0) (𝓝 0) := by
    have hs : ContinuousAt (fun x : Space => (x.1,x.2.1,(0:ℝ))) 0 := by fun_prop
    simpa only [Function.comp_def,chart_zero] using (chart_smooth K D).continuousAt.tendsto.comp hs
  have ho := (Melnikov.Base.open_zero hQ).eventually_joint
  filter_upwards [(hc.prodMk_nhds tendsto_const_nhds).eventually ho] with x hx
  unfold model
  exact sub_eq_zero.mpr (Params.reversible_identity rfl
    (by simp [Params.b,chart]) (by simp [Params.δ,chart]) hx.passes)

lemma second_axis (hQ : 64 ≤ Q) (K D : ℝ) :
    ∀ᶠ x : Space in 𝓝 0, model K D Q (x.1,0,x.2.2) = 0 := by
  let y (x : Space) := chart K D (x.1,0,x.2.2)
  have hc : Tendsto y (𝓝 0) (𝓝 0) := by
    have hs : ContinuousAt (fun x : Space => (x.1,(0:ℝ),x.2.2)) 0 := by fun_prop
    simpa only [Function.comp_def,chart_zero,y] using (chart_smooth K D).continuousAt.tendsto.comp hs
  have ho := (Melnikov.Base.open_zero hQ).eventually_joint
  have hk : ∀ᶠ x : Space in 𝓝 0, 0 < 1+4*x.1 :=
    (show ContinuousAt (fun x : Space => 1+4*x.1) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [(hc.prodMk_nhds tendsto_const_nhds).eventually ho,
    hc.eventually Params.LV.eventually_flat,hk,continuousAt_fst.eventually gain_positive]
    with x hx hf hk' hg
  have hl : Params.LV.locus (y x) (Params.LV.aux (y x)) := by
    have he := q₀_identity hk'.le
    have hb : (y x).B = Bstar x.1 := by
      change (0+x.1)/gain x.1 = _
      rw [zero_add,div_eq_iff (ne_of_gt hg),star_mul hk']
    refine ⟨?_,?_,?_⟩
    · change x.1 = (x.1*q₀ x.1)*(1+x.1*q₀ x.1)
      rw [mul_assoc,he,mul_one]
    · rw [hb]; exact Bstar_identity hk'
    · simp only [y,Params.LV.aux,chart,Params.α,Params.b,Params.k,mul_zero,zero_mul,add_zero]
      linear_combination -x.2.2 * he
  exact Params.LV.closed hl hf (by simp [Params.δ,chart]) (by linarith) hx

lemma axes (hQ : 64 ≤ Q) (K D : ℝ) : Axes (model K D Q) := by
  have hs := (model_smooth hQ K D).of_le (by simp : (2:WithTop ℕ∞) ≤ (⊤:ℕ∞))
  exact (hs.eventually (by simp)).and ((first_axis hQ K D).and (second_axis hQ K D))

end CrossZero.Mixed
