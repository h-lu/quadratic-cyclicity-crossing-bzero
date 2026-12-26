module

public import CrossZero.RadiusAffine

@[expose] public section

/-! The side of the projection boundary forced by three cycles. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def crit (B : ℝ) := B*(1-B)/(1-2*B)^2

@[simp] lemma crit_zero : crit 0 = 0 := by norm_num [crit]

lemma crit_smooth : ContDiffAt ℝ ω crit 0 := by
  unfold crit
  fun_prop (disch := norm_num)

lemma crit_star {k : ℝ} (hk : 0 < 1+4*k) : crit (Bstar k) = k := by
  let v := k*q₀ k
  have hv : v*(1+v) = k := by
    dsimp [v]
    rw [mul_assoc,q₀_identity hk.le,mul_one]
  have hg : Bstar k*(1+2*v) = v := Bstar_identity hk
  have ha : (1-2*Bstar k)*v = Bstar k := by linarith
  have hb : (1-2*Bstar k)*(1+v) = 1-Bstar k := by linarith
  have hd : 1-2*Bstar k ≠ 0 := fun h => by rw [h,zero_mul] at ha; linarith
  rw [crit,div_eq_iff (pow_ne_zero _ hd)]
  calc
    _ = ((1-2*Bstar k)*v)*((1-2*Bstar k)*(1+v)) := by rw [ha,hb]
    _ = (v*(1+v))*(1-2*Bstar k)^2 := by ring
    _ = _ := by rw [hv]

lemma crit_lt_iff {B C : ℝ} (hb : B < 1/2) (hc : C < 1/2) :
    crit C < crit B ↔ C < B := by
  have hb' : 0 < 1-2*B := by linarith
  have hc' : 0 < 1-2*C := by linarith
  rw [crit,crit,div_lt_div_iff₀ (by positivity) (by positivity),← sub_pos,
    show B*(1-B)*(1-2*C)^2-C*(1-C)*(1-2*B)^2 = (B-C)*(1-B-C) by ring,
    mul_pos_iff_of_pos_right (by linarith : 0 < 1-B-C),sub_pos]

lemma critical_side : ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < crit x.1 ↔ Bstar x.2 < x.1 := by
  have ht : Tendsto (fun x : ℝ × ℝ => Bstar x.2) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,Bstar_zero] using
      continuousAt_Bstar_zero.tendsto.comp (continuous_snd.tendsto (0 : ℝ × ℝ))
  have ht' : Tendsto (fun x : ℝ × ℝ => 1+4*x.2) (𝓝 0) (𝓝 1) := by
    simpa using (show Continuous (fun x : ℝ × ℝ => 1+4*x.2) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (continuous_fst.tendsto (0:ℝ × ℝ)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    ht'.eventually (lt_mem_nhds zero_lt_one)] with x h₁ h₂ h₃
  simpa only [crit_star h₃] using crit_lt_iff h₂ h₁

lemma n_three : ∀ᶠ p : Params in 𝓝 0, 3 ≤ p.n → p.k < crit p.B := by
  have ht : Tendsto (fun p : Params => (p.B,p.k,p.α)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun p : Params => (p.1,p.2.1,p.2.2.1)) by fun_prop).tendsto 0
  have he : Tendsto (fun p : Params => (p.B,p.k)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun p : Params => (p.1,p.2.1)) by fun_prop).tendsto 0
  filter_upwards [ht.eventually Mixed.thin_gap, he.eventually critical_side] with p hg h hn
  apply h.mpr
  change 0 < p.B → p.k < kInf p.B p.α → Bstar p.k < p.B at hg
  unfold Params.n bound at hn
  split_ifs at hn <;> grind

def normal (X : QuadField) := par (chart X)

@[simp] lemma normal_zero : normal (X_B 0) = 0 := by simp [normal]

lemma normal_tendsto : Tendsto normal (𝓝 (X_B 0)) (𝓝 0) := by
  unfold normal
  simpa only [Function.comp_def, par_zero] using (continuous_par.tendsto 0).comp chart_tendsto

lemma projection_transport : ∃ r > 0, ∀ᶠ X in 𝓝 (X_B 0), N X H r ≤ (normal X).n := by
  obtain ⟨ρ,hρ,η,hη,h⟩ := projection_upper
  have ht := Params.norm₂_continuous.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show Params.norm₂ 0 < η by simpa))
  refine ⟨ρ/2,half_pos hρ,?_⟩
  filter_upwards [build_chart, chart_tendsto.eventually conjugacy,
    chart_tendsto.eventually (action_small (half_pos hρ)),normal_tendsto.eventually ht]
    with X hb hc ha hn
  have he := hc.2
  rw [hb] at he
  have hf : N (normal X).field H ρ ≤ (normal X).n := h _ _ _ _ _ hn
  apply le_trans _ hf
  unfold normal
  rw [← he]
  apply counted_push_le hc.1
  intro Γ hΓ
  simpa only [add_halves] using hΓ.push ha

end CrossZero.Radius
