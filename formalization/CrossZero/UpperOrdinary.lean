module

public import CrossZero.UpperOpen
public import CrossZero.MixedChart

@[expose] public section

/-! Ordinary parameters give true high-turn passages, with a
smooth comparison of the genuine logarithmic derivative and a
first-order drift error. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {v c a k T M : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)} {z : Zoom}

def OrdinaryAt (p : Settings) (T : ℝ) :=
  p.m = 1 ∧ p.δ = 0 ∧ Ordinary p (foot p.a p.k T)

namespace Side
variable (f : Side w c v a k T)

def finite (z : Zoom) :=
  w.finiteSlope c (fixedV v) (f.Y z) - scaleD c z * f.logRate (zoom z)

lemma finite_c (ho : OrdinaryAt p T) (f : Side w c v p.a p.k T) :
    ContDiffAt ℝ (n+1:ℕ) f.finite (0,p,T) := by
  have hf := (w.finite_smooth (Nat.succ_pos _) (Nat.succ_pos _) ho.1 ho.2.1 ho.2.2
    f.exit f.norm (V := fixedV v) f.level.1 contDiffAt_const).2
  rw [← f.Y0 ho.2.1] at hf
  have hl := f.logRate_c
  rw [← zoom_zero ho.2.1 T] at hl
  exact (hf.comp _ (f := f.Y) ((f.Y_c ho.2.1).of_le
    (by exact_mod_cast (show n+1 ≤ n+2 by omega)))).sub
    ((scaleD_c c).contDiffAt.mul (hl.comp _ (f := zoom) zoom_c.contDiffAt))

lemma finite0 (hd : p.δ = 0) (f : Side w c v p.a p.k T) :
    f.finite (0,p,T) = ordinaryValue (p,foot p.a p.k T) := by
  rw [finite,f.Y0 hd,w.finiteSlope_zero]
  simp [scaleD]

lemma ordinary (ho : OrdinaryAt p T) (hM : Fits M p.a p.k) (f : Side w c v p.a p.k T) :
    ∃ C > 0, ∀ᶠ z in 𝓝 ((0:ℝ),p,T), 0 < z.1 → z.2.1.m = 1 →
      f.Live (zoom z) ∧
        |f.action (scaleD c z) (zoom z) - (f.finite z + commonSlope c z.1)| ≤ C*|z.2.1.δ| := by
  obtain ⟨C,hC,he⟩ := w.ordinary_near (Nat.succ_pos _) (Nat.succ_pos _)
    hM.1 hM.2.1 ho.2.1 ho.2.2 f.exit f.norm f.valid f.level
  have ht := (f.Y_c ho.2.1).continuousAt.tendsto
  rw [f.Y0 ho.2.1] at ht
  have hz := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,T)
  rw [zoom_zero ho.2.1] at hz
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually he,hz.eventually f.nearby] with z h h' hr hm
  have ho' := h hr hm
  have hh := h' (by simp [zoom,hm,hr])
  refine ⟨⟨hh.self_of_nhds.domain.mpr ho'.domain,hh⟩,?_⟩
  have hl : |f.slopeAction (scaleD c z) (zoom z) -
      (w.finiteSlope c (fixedV v) (f.Y z) + commonSlope c z.1)| ≤ C*|z.2.1.δ| := ho'.slope
  rw [action,finite,show ∀ x y z t : ℝ, x-y-(z-y+t) = x-(z+t) by intros;ring]
  exact hl

end Side

end CrossZero.UpperArc
