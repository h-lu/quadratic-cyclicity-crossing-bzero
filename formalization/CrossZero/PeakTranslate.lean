module

public import CrossZero.PeakRelative

@[expose] public section

/-! Translate the two arguments of a smooth quantity by the same
distance from their own feet. A small mismatch of feet does not
change the normalized difference on the zero-scale face. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


abbrev Moving := Zoom × ℝ × ℝ
def leftArg (x : Moving × ℝ) := atTime (twist x.1.1 x.2) x.1.2.1
def rightArg (x : Moving × ℝ) := atTime (revZ (twist x.1.1 x.2)) (x.1.2.1+x.1.2.2*x.2)

@[fun_prop] lemma leftArg_c {n : ℕ∞ω} : ContDiff ℝ n leftArg := by
  unfold leftArg atTime twist Settings.a Settings.m Settings.b Settings.k Settings.g Settings.δ
  fun_prop

@[fun_prop] lemma rightArg_c {n : ℕ∞ω} : ContDiff ℝ n rightArg := by
  unfold rightArg atTime revZ swap Settings.flip twist Settings.a Settings.m Settings.b Settings.k
    Settings.g Settings.δ
  fun_prop

lemma rightArg_zero (x : Moving) : rightArg (x,0) = leftArg (x,0) := by
  simp only [rightArg,leftArg,twist_zero,mul_zero,add_zero]

def slowP (p : Settings) (t : ℝ) : Settings := ((p.m,0),(p.k,t),(p.g,0))

lemma slowRay_twist (p : Settings) (t : ℝ) :
    twist (slowRay p) t = (0,slowP p t,0) := by
  simp [slowRay,slowP,twist,Settings.m,Settings.a,Settings.k,Settings.b,Settings.g,Settings.δ]

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

lemma slowP_eq : slowP p β = p := congrArg (fun z : Zoom => z.2.1)
  ((slowRay_twist p β).symm.trans s.ray_eq)

lemma translate {D : Zoom → ℝ} {C : ℝ → ℝ}
    (hY : Tendsto Y F (𝓝 y)) (hR : Tendsto (fun i => (R i - Y i)/ρ i) F (𝓝 0))
    (hl : ContDiffAt ℝ 2 D (0,p,y)) (hr : ContDiffAt ℝ 2 D (0,p.flip,y))
    (hc : ContinuousAt C β) (hf : ∀ᶠ t in 𝓝 β,
      D (0,(slowP p t).flip,y) - D (0,slowP p t,y) = t*C t) :
    Tendsto (fun i => (D (atTime (revZ (Z i)) (R i)) - D (atTime (Z i) (Y i)))/ρ i)
      F (𝓝 (C β)) := by
  let q := (slowRay p,y,(0:ℝ))
  let H (x : Moving × ℝ) := D (rightArg x)-D (leftArg x)
  have hl' (t : ℝ) : leftArg (q,t) = (0,slowP p t,y) := by
    simp only [leftArg,q,slowRay_twist,atTime]
  have hr' (t : ℝ) : rightArg (q,t) = (0,(slowP p t).flip,y) := by
    simp only [rightArg,q,slowRay_twist,zero_mul,add_zero,atTime,revZ,swap]
  have h₁ : ContDiffAt ℝ 2 D (leftArg (q,β)) := by rw [hl',s.slowP_eq];exact hl
  have h₂ : ContDiffAt ℝ 2 D (rightArg (q,β)) := by rw [hr',s.slowP_eq];exact hr
  have hH : ContDiffAt ℝ 2 H (q,β) :=
    (h₂.comp _ (f := rightArg) rightArg_c.contDiffAt).sub (h₁.comp _ leftArg_c.contDiffAt)
  have ht := ray_limit (s.ray_t.prodMk_nhds (hY.prodMk_nhds hR)) s.scale s.positive hH
    (fun x => by simp only [H,rightArg_zero,sub_self]) hc
    (hf.mono fun t ht => by change H (q,t) = _;simp only [H,hl',hr',ht])
  apply ht.congr'
  filter_upwards [s.positive] with i hi
  simp only [H,leftArg,rightArg,twist_cancel _ hi.ne',div_mul_cancel₀ _ hi.ne',add_sub_cancel]

lemma feet (hm : Match i₀ i₁) :
    Tendsto (fun i => i₀.L (zoom (Z i))) F (𝓝 1) ∧
    Tendsto (fun i => i₁.L (swap (zoom (Z i)))) F (𝓝 1) ∧
    Tendsto (fun i => (i₁.L (swap (zoom (Z i))) - i₀.L (zoom (Z i)))/ρ i) F (𝓝 0) := by
  have h₁ := i₀.L_c.continuousAt.tendsto.comp s.zoom_t
  have h₂ := i₁.L_c.continuousAt.tendsto.comp ((swap_t p.a).comp s.zoom_t)
  have he : pos 0 = 1 := by nlinarith [pos_eq 0,pos_pos 0]
  rw [i₀.L₀,show pos (-p.a) = 1 by rw [s.axis,neg_zero,he]] at h₁
  rw [i₁.L₀,show pos (- -p.a) = 1 by rw [s.axis,neg_zero,neg_zero,he]] at h₂
  refine ⟨h₁,h₂,?_⟩
  rw [← hm.L_eq s.axis]
  exact s.relative (i₀.L_c.of_le (by norm_num))

end Dominant
end CrossZero.UpperArc.Peak
