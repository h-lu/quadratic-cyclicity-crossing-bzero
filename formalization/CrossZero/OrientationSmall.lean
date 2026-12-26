module

public import CrossZero.OrientationArithmetic

@[expose] public section

/-! Relative errors that vanish with scale cannot reverse
orientation or produce a zero with aG=0. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Center
variable {D N : Data → ℝ} {u v j s a k T G A C c : ℝ}

def size (x : Axes) := |x.2|+|coef x|
def scale (c : ℝ) (x : Data) := c*rad x.1

theorem Coeffs.orient (hd : Coeffs D (origin a k T G A) u v)
    (hn : Coeffs N (origin a k T G A) j s)
    (hu : u < 0) (hdet : 0 < u*s-v*j) (hC : 0 < C) (c : ℝ) :
    ∀ᶠ x in 𝓝 (origin a k T G A,(0:ℝ)), 0 < rad x.1 → 0 < size x.1 →
      |x.2| ≤ scale c x*size x.1 → |D x| ≤ C*|x.2| → coef x.1*N x < 0 := by
  obtain ⟨P,Q,W,hP,hQ,hW,hp,hq,he⟩ := hd
  obtain ⟨J,S,L,hJ,hS,hL,hj,hs,hf⟩ := hn
  let p := (origin a k T G A,(0:ℝ))
  let eps (x : Data) := (C+|W x|)*scale c x
  let eta (x : Data) := |L x| * scale c x
  let det (x : Data) := P x*S x-Q x*J x
  let left (x : Data) := (|P x|+|Q x|)*(|J x| * eps x+|P x| * eta x)
  let right (x : Data) := det x*(|P x|-eps x)
  have hc : ContinuousAt (scale c) p :=
    continuousAt_const.mul ((rad_c (n := 1)).continuous.continuousAt.comp continuousAt_fst)
  have hε : ContinuousAt eps p := (continuousAt_const.add hW.abs).mul hc
  have hη : ContinuousAt eta p := hL.abs.mul hc
  have ht : ContinuousAt det p := (hP.mul hS).sub (hQ.mul hJ)
  have hl : ContinuousAt left p :=
    (hP.abs.add hQ.abs).mul ((hJ.abs.mul hε).add (hP.abs.mul hη))
  have hr : ContinuousAt right p := ht.mul (hP.abs.sub hε)
  have ht' : 0 < det p := by simp only [p,det,hp,hq,hj,hs];exact hdet
  have hh : left p < right p := by
    have hz : scale c p = 0 := by simp [scale,p]
    simp only [left,right,eps,eta,hz,mul_zero,add_zero,_root_.sub_zero]
    exact mul_pos ht' (abs_pos.mpr (hp.trans_lt hu).ne)
  filter_upwards [he,hf,hP.eventually (gt_mem_nhds (hp.trans_lt hu)),ht.eventually
    (lt_mem_nhds ht'),hl.eventually_lt hr hh] with x h₁ h₂ hu' hd' hv' hx hm hδ hz
  rw [h₁ hx] at hz
  exact orient_det hu' hd' hm hv' (error_value hδ hz hC) (error_num hδ (h₂ hx))

lemma control {H A B δ : ℝ} (hh : 0 < H) (hs : H ≤ 1)
    (hp : 0 < H*|A|+H^3*|B|) (hd : |δ| ≤ H*|A|+H^3*|B|) :
    0 < |A|+|B| ∧ |δ| ≤ H*(|A|+|B|) := by
  have he : H*|A|+H^3*|B| ≤ H*(|A|+|B|) := by
    rw [mul_add]
    have hu : H^3 ≤ H := pow_le_of_le_one hh.le hs (by decide)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  exact ⟨pos_of_mul_pos_right (hp.trans_le he) hh.le,hd.trans he⟩

end CrossZero.UpperArc.Center
