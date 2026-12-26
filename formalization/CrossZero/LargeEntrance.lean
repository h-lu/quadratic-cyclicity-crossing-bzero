module

public import CrossZero.OrdinaryDirection

@[expose] public section

/-! Finite interior upper arcs in the large slow scale H=√B.
The term with log m is common to both sides. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {v c a k T M : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)} {z : Zoom}

def Far (p : Settings) := p.m = 0 ∧ p.g = 1 ∧ p.δ = 0 ∧ |p.b| < 2

lemma Far.flip (h : Far p) : Far p.flip := by simpa [Far] using h

def largeCommon (c : ℝ) (z : Zoom) :=
  commonSlope c z.1 + (2*scaleD c z-1)*Real.log z.2.1.m

lemma largeCommon_rev (c : ℝ) (z : Zoom) : largeCommon c (revZ z) = largeCommon c z := rfl

namespace Side
variable (f : Side w c v a k T)

def far (z : Zoom) := w.largeSlope c (fixedV v) (f.Y z) +
  (scaleD c z-1)*Real.log (f.L (zoom z)) - scaleD c z*f.logRate (zoom z)

lemma far_c (ho : Far p) (f : Side w c v p.a p.k T) :
    ContDiffAt ℝ (n+1:ℕ) f.far (0,p,T) := by
  have hd := ho.2.2.1
  have hf := (w.large_smooth (Nat.succ_pos _) (Nat.succ_pos _) ho.1 hd ho.2.1 ho.2.2.2
    (f.entrance.reg.foot_pos p.a).le f.exit f.norm (V := fixedV v) f.level.1 contDiffAt_const).2
  rw [← f.Y0 hd] at hf
  have hl := f.logRate_c
  have hg := f.entrance.smooth
  have hp := f.entrance.value
  rw [← zoom_zero hd T] at hl hg hp
  have hc : ContDiffAt ℝ (n+1:ℕ) (fun z => Real.log (f.L (zoom z))) (0,p,T) :=
    ((hg.of_le (by exact_mod_cast (show n+1 ≤ n+2 by omega))).comp
    (0,p,T) (f := zoom) zoom_c.contDiffAt).log (hp.trans_gt (f.entrance.reg.foot_pos p.a)).ne'
  exact ((hf.comp _ (f := f.Y) ((f.Y_c hd).of_le
    (by exact_mod_cast (show n+1 ≤ n+2 by omega)))).add
    (((scaleD_c c).contDiffAt.sub contDiffAt_const).mul hc)).sub
    ((scaleD_c c).contDiffAt.mul (hl.comp _ (f := zoom) zoom_c.contDiffAt))

lemma far0 (hm : p.m = 0) (hd : p.δ = 0) (f : Side w c v p.a p.k T) :
    f.far (0,p,T) = angle p - Real.log (foot p.a p.k T) := by
  rw [far,f.Y0 hd,w.largeSlope_zero c _ hm,zoom_zero hd,f.entrance.value]
  simp [scaleD,sub_eq_add_neg]

lemma large (ho : Far p) (hM : Fits M p.a p.k) (f : Side w c v p.a p.k T) :
    ∃ C > 0, ∀ᶠ z in 𝓝 ((0:ℝ),p,T), 0 < z.1 → 0 < z.2.1.m → z.2.1.g = 1 →
      f.Live (zoom z) ∧
        |f.action (scaleD c z) (zoom z) - (f.far z + largeCommon c z)| ≤ C*|z.2.1.δ| := by
  have hd := ho.2.2.1
  obtain ⟨C,hC,he⟩ := w.large_near (Nat.succ_pos _) (Nat.succ_pos _)
    hM.1 hM.2.1 hd ho.1 ho.2.2.2 (f.entrance.reg.foot_pos p.a).le f.exit f.norm f.valid f.level
  have ht := (f.Y_c hd).continuousAt.tendsto
  rw [f.Y0 hd] at ht
  have hz := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,T)
  rw [zoom_zero hd] at hz
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually he,hz.eventually f.nearby] with z h h' hr hm hg
  have hh := h' (mul_pos hr hm)
  have ho' := h ⟨hr,hm,hh.self_of_nhds.sign,hg⟩
  refine ⟨⟨hh.self_of_nhds.domain.mpr ho'.domain,hh⟩,?_⟩
  have hl := ho'.slope
  change |w.adjustedSlope c v (f.Y z)-w.largeSlope c (fixedV v) (f.Y z)| ≤ C*|z.2.1.δ| at hl
  rw [Weight.adjustedSlope] at hl
  refine le_trans (le_of_eq (congrArg abs ?_)) hl
  change f.slopeAction (scaleD c z) (zoom z) - scaleD c z*f.logRate (zoom z) -
    (f.far z + largeCommon c z) = f.slopeAction (scaleD c z) (zoom z) -
    (largeLog c z.1 z.2.1.m (f.L (zoom z)) + scaleD c z * Real.log (scaleD c z))
    - w.largeSlope c (fixedV v) (f.Y z)
  unfold far largeCommon largeLog commonSlope scaleD
  ring

end Side
end CrossZero.UpperArc
