module

public import CrossZero.TwinVariables

@[expose] public section

/-! A smooth error vanishing on the zero-scale face and the
symmetric axis is small relative to |a|+|b|, even for sequences
approaching that axis much faster than the scale. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal Fiber
variable {a k T γ β c : ℝ} {F : Data → ℝ} {p : Data}

def Small (F : Data → ℝ) (p : Data) :=
  ∃ U V W : Data → ℝ, ContinuousAt U p ∧ ContinuousAt V p ∧ ContinuousAt W p ∧
    U p = 0 ∧ V p = 0 ∧
    ∀ᶠ x in 𝓝 p, F x = coeff x*U x + tilt x*V x + drift x*W x

def BaseZero (F : Data → ℝ) (p : Data) :=
  ∀ᶠ x in 𝓝 p, radius x = 0 → drift x = 0 → F x = 0

lemma BaseZero.diff (h : BaseZero F p) : BaseZero (diff F) p := by
  filter_upwards [eventually_eventually_nhds.mpr h] with x hx hr hd
  have hc : Tendsto (level x) (𝓝 (height x)) (𝓝 x) := by
    simpa only [level_self] using
      (show Continuous (level x) by unfold level;fun_prop).tendsto (height x)
  have he : (fun t => F (level x t)) =ᶠ[𝓝 (height x)] (fun _ => 0) := by
    filter_upwards [hc.eventually hx] with t ht
    exact ht hr hd
  exact he.deriv.self_of_nhds.trans (deriv_const _ _)

lemma diff_rev (h : ∀ x, F (Far.x₀ x) = 0) (x : Data) : diff F (Far.x₀ x) = 0 := by
  have he : (fun t => F (level (Far.x₀ x) t)) = fun _ => 0 := funext fun t => h (level x t)
  change deriv (fun t => F (level (Far.x₀ x) t)) _ = 0
  rw [he,deriv_const]

lemma small_symmetric (hc : ContDiffAt ℝ 2 F (ref 0 k 0 γ T))
    (hz : BaseZero F (ref 0 k 0 γ T)) (hf : ∀ x, F (Far.x₀ x) = 0) :
    Small F (ref 0 k 0 γ T) := by
  let p := ref 0 k 0 γ T
  have h₁ : ContDiffAt ℝ 2 (fun y => F (y,0)) p.1 :=
    hc.comp _ (f := fun y => (y,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have h₂ : ContDiffAt ℝ 2 (fun y => F ((y,0),0)) p.1.1 :=
    h₁.comp _ (f := fun y => (y,0)) (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨Far.bPart F,Far.aPart F,Far.dPart F,
    (divide_smooth_zero (n := 0) h₁).continuousAt.comp (f := Prod.fst) continuousAt_fst,
    (divide_smooth_zero (n := 0) h₂).continuousAt.comp (f := fun x : Data => x.1.1) continuousAt_fst.fst,
    (divide_smooth_zero (n := 0) hc).continuousAt,?_,?_,Eventually.of_forall fun x => Far.split _ _ (hf x)⟩
  · apply divide_zero (f := fun y => F (y,0)) (p := p.1.1) (t := 0) _ (hf p)
    have ht : ContinuousAt (fun t => ((p.1.1,t),(0:ℝ))) (0:ℝ) := by fun_prop
    filter_upwards [ht.eventually hz] with t h
    exact h rfl rfl
  · apply divide_zero (f := fun y => F ((y,0),0)) (p := p.1.1.1) (t := 0) _ (hf p)
    have ht : ContinuousAt (fun t => (((p.1.1.1,t),(0:ℝ)),(0:ℝ))) (0:ℝ) := by fun_prop
    filter_upwards [ht.eventually hz] with t h
    exact h rfl rfl

lemma small (hc : ContDiffAt ℝ 2 F (ref a k β γ T)) (hz : BaseZero F (ref a k β γ T))
    (hb : a = 0 → β = 0) (hf : a = 0 → ∀ x, F (Far.x₀ x) = 0) :
    Small F (ref a k β γ T) := by
  by_cases ha : a = 0
  · have h := hf ha
    specialize hb ha
    subst a β
    exact small_symmetric hc hz h
  have ht : ContinuousAt tilt (ref a k β γ T) := by unfold tilt;fun_prop
  refine ⟨fun _ => 0,fun x => F x / tilt x,fun _ => 0,
    continuousAt_const,hc.continuousAt.div ht ha,continuousAt_const,rfl,?_,?_⟩
  · simp only [hz.self_of_nhds rfl rfl,zero_div]
  filter_upwards [ht.eventually_ne ha] with x hx
  rw [mul_div_cancel₀ _ hx,mul_zero,mul_zero,add_zero,zero_add]

lemma Small.bound (h : Small F p) (hr : radius p = 0) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 p, |drift x| ≤ c*radius x*mag x → |F x| ≤ ε*mag x := by
  obtain ⟨U,V,W,hu,hv,hw,h₁,h₂,hf⟩ := h
  have hc : ContinuousAt (fun x => |U x| + |V x| + |W x| * (c*radius x)) p := by
    unfold radius;fun_prop
  filter_upwards [hf,hc.eventually (gt_mem_nhds (by simpa [hr,h₁,h₂] using he))] with x hx hi hδ
  rw [hx]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  have hm := add_nonneg (abs_nonneg (coeff x)) (abs_nonneg (tilt x))
  have hj := mul_le_mul_of_nonneg_right hi.le hm
  have hk := mul_le_mul_of_nonneg_right hδ (abs_nonneg (W x))
  unfold mag at hk ⊢
  linarith [mul_nonneg (abs_nonneg (coeff x)) (abs_nonneg (V x)),
    mul_nonneg (abs_nonneg (tilt x)) (abs_nonneg (U x))]

end CrossZero.UpperArc.Twin
