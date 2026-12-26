module

public import CrossZero.TwinLeading

@[expose] public section

/-! The smooth numerator divided by its positive factor has the
claimed leading bracket in value and height derivative. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {N : ℕ} {v c a k T M β γ : ℝ} {x : Data}
  {b : Chart (outer M) (3+1)} {w : Weight b (N+1)}

def bracket (f : Side w c v a k T) (g : Side w c v (-a) k T) (x : Data) :=
  numerator f g (Z x)/mult x
def residual (f : Side w c v a k T) (g : Side w c v (-a) k T) (x : Data) := bracket f g x-lead x

lemma ref_regular (h : Regular k T) : Regular (K (ref a k β γ T)) (height (ref a k β γ T)) := h

lemma nearby (h : Regular k T) (a β γ : ℝ) :
    ∀ᶠ x in 𝓝 (ref a k β γ T), Regular (K x) (height x) :=
  (show ContinuousAt (fun x : Data => (K x,height x)) (ref a k β γ T) by
    unfold K height;fun_prop).eventually h.near

lemma bracket_c (f : Side w c v a k T) (g : Side w c v (-a) k T) (β γ : ℝ) :
    ContDiffAt ℝ 3 (bracket f g) (ref a k β γ T) := by
  have hn : ContDiffAt ℝ 3 (numerator f g) (Z (ref a k β γ T)) :=
    numerator_c (p := bounded a k β γ) rfl f g
  exact (hn.comp _ (f := Z) Z_c.contDiffAt).div (mult_c (ref_regular f.entrance.reg) 2)
    (mult_pos (ref_regular f.entrance.reg)).ne'

lemma residual_c (f : Side w c v a k T) (g : Side w c v (-a) k T) (β γ : ℝ) :
    ContDiffAt ℝ 3 (residual f g) (ref a k β γ T) :=
  (bracket_c f g β γ).sub (lead_c (ref_regular f.entrance.reg) 2)

lemma residual_zero (f : Side w c v a k T) (g : Side w c v (-a) k T) (β γ : ℝ) :
    BaseZero (residual f g) (ref a k β γ T) := by
  have ht : Tendsto (fun x : Data => (setting x,height x)) (𝓝 (ref a k β γ T))
      (𝓝 (bounded a k β γ,T)) := ((Z_c (s := 1)).continuous.tendsto (ref a k β γ T)).snd_nhds
  filter_upwards [ht.eventually (zero_face (p := bounded a k β γ) f g),
    nearby f.entrance.reg a β γ] with x hx hr h₀ hd
  have he : numerator f g (0,setting x,height x) = leadingN (setting x) (height x) := (hx hd).2
  rw [residual,bracket,Z,zoomAt,h₀,he,leading_eq hr,mul_div_cancel_left₀ _ (mult_pos hr).ne',
    sub_self]

lemma residual_rev (f : Side w c v a k T) (g : Side w c v (-a) k T) (hs : f.L = g.L)
    (x : Data) : residual f g (Far.x₀ x) = 0 := by
  rw [residual,bracket,zero_rev f g hs]
  simp [lead,coeff,tilt,Far.x₀]

lemma residual_small (h : Touch (bounded a k β γ) T) (f : Side w c v a k T)
    (g : Side w c v (-a) k T) (hs : a = 0 → f.L = g.L) :
    Small (residual f g) (ref a k β γ T) ∧ Small (diff (residual f g)) (ref a k β γ T) := by
  have hb : a = 0 → β = 0 := by
    intro ha
    have h₁ : β = foot a k T - foot (-a) k T := h.1
    rw [h₁,ha,neg_zero,sub_self]
  have hc := residual_c f g β γ
  have hz := residual_zero f g β γ
  exact ⟨small (hc.of_le (by norm_num)) hz hb (fun ha => residual_rev f g (hs ha)),
    small (diff_c (n := 2) hc) hz.diff hb (fun ha => diff_rev (residual_rev f g (hs ha)))⟩

lemma bracket_diff (f : Side w c v a k T) (g : Side w c v (-a) k T)
    (h : Regular (K x) (height x)) (hc : ContDiffAt ℝ 3 (bracket f g) x) :
    diff (residual f g) x = diff (bracket f g) x - tilt x * diff tiltWeight x := by
  rw [← lead_diff h]
  exact ((diff_eq (x := x) (t := height x) (n := 2) hc).sub
    (diff_eq (x := x) (t := height x) (n := 2) (lead_c h 2))).deriv

end CrossZero.UpperArc.Twin
