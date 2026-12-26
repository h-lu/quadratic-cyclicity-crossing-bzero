module

public import CrossZero.CuspMotion

@[expose] public section

/-! Use the reciprocal weights from the stationary numerator. Their
extra denominators tend to one also for stopping sequences. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ} {Y R U : Foot → ℝ}

def Change (W : Weight b (N+1)) (c v : ℝ) (Y : Foot → ℝ)
    (Z : ι → Zoom) (T : ι → ℝ) (F : Filter ι) : Prop :=
  ∃ A > (0:ℝ), ∀ᶠ i in F, 0 < speedAt W c v Y (Z i) ∧
    ∃ s, HasDerivAt (lowerJ W c v (scaleD c (Z i)) Y ∘ slide (zoom (Z i)) (T i)) s 0 ∧
      A ≤ (Z i).1*speedAt W c v Y (Z i)*s

lemma change (h : Station W c v p.a p.k) (hd : p.δ = 0) (hz : Tendsto Z F (𝓝 (0,p,0)))
    (ht : Tendsto T F (𝓝 0)) (hY : ContDiffAt ℝ 1 Y (atLimit p.a p.k,0))
    (hy : 0 ≤ Y (atLimit p.a p.k,0)) (hr : Tendsto (fun i => rel Y (T i) (Z i)) F (𝓝 0))
    (ho : ∀ᶠ i in F, b.OpenPath c (withFoot Y (Z i))) : Change W c v Y Z T F := by
  obtain ⟨A,hA,hu⟩ := coercive h hd hy
  have hx := zoom_lim hz hd
  have hf := foot_lim hd hz hY.continuousAt
  have hi := W.denominator_near (Nat.succ_pos _) h.exit h.norm hy
    (V := fixedV v) h.level contDiffAt_const
  have he := hi.self_of_nhds.2.2.continuousAt
  rw [← zoom_zero hd] at he
  have hD := he.tendsto.comp (((zoom_c (s := 1)).continuous.tendsto _).comp hf)
  rw [W.denominator_zero (Nat.succ_pos _)] at hD
  refine ⟨A/2,half_pos hA,?_⟩
  filter_upwards [(ht.prodMk_nhds (hr.prodMk_nhds hf)).eventually hu,ho,
    hx.eventually (hY.eventually (by simp)),hD.eventually (Ioo_mem_nhds zero_lt_one one_lt_two)]
    with i hb hi hY' hD'
  obtain ⟨hc,hp,hm⟩ := hb hi
  have h₁ : 0 < W.denominator c (fixedV v) (zoom (withFoot Y (Z i))) := hD'.1
  refine ⟨div_pos hp h₁,_,lowerJ_deriv hc (hY'.differentiableAt one_ne_zero) (T i),?_⟩
  rw [speedAt,Weight.reduced,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ h₁]
  exact (show A/2*W.denominator c (fixedV v) (zoom (withFoot Y (Z i))) ≤ A by
    exact (mul_le_mul_of_nonneg_left hD'.2.le (half_pos hA).le).trans (by simp)).trans
      (hm (paramD Y (T i) (zoom (Z i))) rfl)

def least (W : Weight b (N+1)) (c v : ℝ) (Y R : Foot → ℝ) (z : Zoom) :=
  min (speedAt W c v Y z) (speedAt W c v R (revZ z))

lemma both_lower {s t A B : ℝ} (hr : 0 < r) (hl : 0 < l) (hu : 0 < u)
    (ha : 0 < A) (hb : 0 < B) (hs : A ≤ r*l*s) (ht : B ≤ r*u*t) :
    min A B ≤ r*min l u*(s+t) := by
  have hp := pos_of_mul_pos_right (ha.trans_le hs) (mul_pos hr hl).le
  have hq := pos_of_mul_pos_right (hb.trans_le ht) (mul_pos hr hu).le
  rcases le_total l u with h|h
  · rw [min_eq_left h,mul_add]
    exact (min_le_left ..).trans (hs.trans (le_add_of_nonneg_right (by positivity)))
  rw [min_eq_right h,mul_add]
  exact (min_le_right ..).trans (ht.trans (le_add_of_nonneg_left (by positivity)))

end CrossZero.Cusp
