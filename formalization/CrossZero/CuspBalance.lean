module

public import CrossZero.CuspWeight
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! Oppositely oriented variations on the two lower passages give a
strict sign for the derivative of the complete logarithmic ratio. -/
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

def balance (W : Weight b (N+1)) (c v d : ℝ) (Y R U : Foot → ℝ) (x : Foot) :=
  lowerJ W c v d R (UpperArc.swap x)-lowerJ W c v d Y x+d*U x

def Tiny (W : Weight b (N+1)) (c v : ℝ) (Y R U : Foot → ℝ)
    (Z : ι → Zoom) (T : ι → ℝ) (F : Filter ι) : Prop :=
  ∃ u : ι → ℝ, (∀ᶠ i in F, HasDerivAt (U ∘ slide (zoom (Z i)) (T i)) (u i) 0) ∧
    Tendsto (fun i => (Z i).1*least W c v Y R (Z i)*(scaleD c (Z i)*u i)) F (𝓝 0)

lemma balance_change (hl : Change W c v Y Z T F) (hr : Change W c v R (revZ ∘ Z) T F)
    (hp : ∀ᶠ i in F, 0 < (Z i).1) (hu : Tiny W c v Y R U Z T F) :
    ∀ᶠ i in F, ∃ e < (0:ℝ), HasDerivAt
      (balance W c v (scaleD c (Z i)) Y R U ∘ slide (zoom (Z i)) (T i)) e 0 := by
  obtain ⟨A,hA,ha⟩ := hl
  obtain ⟨B,hB,hb⟩ := hr
  obtain ⟨u,hd,ht⟩ := hu
  filter_upwards [ha,hb,hp,hd,ht.eventually (gt_mem_nhds (lt_min hA hB))]
    with i hi hj hk hv hw
  obtain ⟨h₁,s,hs,hs'⟩ := hi
  obtain ⟨h₂,t,ht,ht'⟩ := hj
  let z := Z i
  let d := scaleD c z
  have he : HasDerivAt (fun a => lowerJ W c v d R (UpperArc.swap (slide (zoom z) (T i) a)))
      (-t) 0 := by
    have h := ht.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (neg_zero)
    simp only [Function.comp_def,revZ_zoom,slide_swap,mul_neg,mul_one] at h ⊢
    exact h
  refine ⟨-t-s+d*u i,?_,(he.sub hs).add (hv.const_mul d)⟩
  have hM : 0 < least W c v Y R z := lt_min h₁ h₂
  have hL : min A B ≤ z.1*least W c v Y R z*(s+t) := both_lower hk h₁ h₂ hA hB hs' ht'
  have h' : d*u i < s+t := lt_of_mul_lt_mul_left (hw.trans_le hL) (mul_pos hk hM).le
  linarith only [h']

lemma least_lim (hl : Station W c v p.a p.k) (hr : Station W c v p.flip.a p.flip.k)
    (hd : p.δ = 0) (hz : Tendsto Z F (𝓝 (0,p,0)))
    (hY : ContinuousAt Y (atLimit p.a p.k,0))
    (hR : ContinuousAt R (atLimit p.flip.a p.flip.k,0))
    (hy : 0 ≤ Y (atLimit p.a p.k,0)) (hr' : 0 ≤ R (atLimit p.flip.a p.flip.k,0)) :
    ∃ m, Tendsto (least W c v Y R ∘ Z) F (𝓝 m) := by
  exact ⟨_,(speed_lim hl hd hz hY hy).min
    (speed_lim hr (by simp [hd]) (rev_lim hz) hR hr')⟩

end CrossZero.Cusp
