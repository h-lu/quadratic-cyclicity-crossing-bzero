module

public import CrossZero.TwinAnchor

@[expose] public section

/-! Choose one fixed inner cut with simultaneous bounds on every
intermediate height, without assuming a fixed passage width. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {N : ℕ} {v c a k T M s y β γ : ℝ} {x : Data}
  {b : Chart (outer M) (3+1)} {w : Weight b (N+1)}

lemma band {P : Data → Prop} {p : Data} (h : ∀ᶠ x in 𝓝 p, P x) :
    ∀ᶠ s in 𝓝[<] (height p), ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc s (height x), P (level x t) := by
  have hh : ∀ᶠ q in 𝓝 (p,height p), P (vary q) :=
    ((vary_c (s := 1)).continuous.tendsto (p,height p)).eventually h
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨u,v,⟨h₁,h₂⟩,h₃⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hc : ContinuousAt height p := by unfold height;fun_prop
  filter_upwards [Ioo_mem_nhdsLT h₁] with s hs
  filter_upwards [hU,hc.eventually (gt_mem_nhds h₂)] with x hx hy
  intro t ht
  exact @hUV (x,t) ⟨hx,h₃ ⟨hs.1.trans_le ht.1,ht.2.trans_lt hy⟩⟩

def gentle (L : ℝ) (P : Data → ℝ) (x : Data) :=
  ContDiffAt ℝ 3 P x ∧ -L ≤ diff P x

structure Window (f : Side w c v a k T) (g : Side w c v (-a) k T)
    (κ ε μ L : ℝ) (x : Data) : Prop where
  valid : ready f g x
  rate : Control c κ ε (bracket f g) x
  size : μ ≤ mult x
  left : gentle L (leftP f) x
  right : gentle L (rightP g) x

lemma window (h : Touch (bounded a k β γ) T) (f : Side w c v a k T)
    (g : Side w c v (-a) k T) (hs : a = 0 → f.L = g.L) :
    ∃ κ > 0, ∃ ε > 0, ∃ μ > 0, ∃ L > 0,
      ∀ᶠ x in 𝓝 (ref a k β γ T), Window f g κ ε μ L x := by
  let p := ref a k β γ T
  have hr : Regular (K p) (height p) := f.entrance.reg
  obtain ⟨κ,hκ,ε,he,hc⟩ := controlled h f g hs
  have hp := mult_pos hr
  have ht := (mult_c hr 0).continuousAt.eventually (lt_mem_nhds (half_lt_self hp))
  let L := |diff (leftP f) p| + |diff (rightP g) p| + 1
  have hl : -L < diff (leftP f) p := by
    unfold L
    linarith [neg_le_abs (diff (leftP f) p), abs_nonneg (diff (rightP g) p)]
  have hu : -L < diff (rightP g) p := by
    unfold L
    linarith [neg_le_abs (diff (rightP g) p), abs_nonneg (diff (leftP f) p)]
  have h₁ := leftP_c f β γ
  have h₂ := rightP_c g β γ
  refine ⟨κ,hκ,ε,he,_,half_pos hp,L,by unfold L;positivity,?_⟩
  filter_upwards [ready_near f g β γ,hc,ht,h₁.eventually (by simp),h₂.eventually (by simp),
    (diff_c (n := 2) h₁).continuousAt.eventually (lt_mem_nhds hl),
    (diff_c (n := 2) h₂).continuousAt.eventually (lt_mem_nhds hu)] with x ha hb hd hF hG hL hR
  exact ⟨ha,hb,hd.le,⟨hF,hL.le⟩,⟨hG,hR.le⟩⟩

end CrossZero.UpperArc.Twin
