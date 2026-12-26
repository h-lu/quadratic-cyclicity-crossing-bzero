module

public import CrossZero.EquatorOuterLeg

@[expose] public section

/-! Genuine open lower paths and the cost difference, with the
singular logarithm removed, on the large scale. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {N : ℕ}
    {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Peak (twist untwist twist_c twist_zero twist_cancel)
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {ρ : ι → ℝ} {j r β : ℝ}
variable (f g)

def Outer (c : ℝ) (z : Zoom) :=
  LargePositive z ∧ (field c z).openTurn (height c z)

def measure (c : ℝ) (z : Zoom) := (field c z).D (scaleD c z) (height c z)
def lFoot (z : Zoom) := f.L (zoom z)
def rFoot (z : Zoom) := g.L (zoom (revZ z))
def rawCost (z : Zoom) := w.costSlope c v (g.Y (revZ z))-w.costSlope c v (f.Y z)
def gapCost (z : Zoom) := rawCost f g z-logRatio c z.1 (lFoot f z) (rFoot g z)

lemma zoom_ray (a β : ℝ) : zoom (ray a β) = tip a := zoom_tip rfl rfl rfl

lemma zoom_t (a β : ℝ) : Tendsto zoom (𝓝 (ray a β)) (𝓝 (tip a)) := by
  rw [← zoom_ray a β]
  exact (zoom_c (s := 1)).continuous.tendsto _

lemma Leg.Y_t (f : Leg w c v a) (β : ℝ) :
    Tendsto f.Y (𝓝 (ray a β)) (𝓝 (ray a β)) := by
  have ht := (f.Y_c (p := large a β) rfl rfl rfl).continuousAt.tendsto
  rw [f.Y_zero] at ht
  exact ht

lemma rev_ray (a β : ℝ) : revZ (ray a β) = ray (-a) (-β) := by
  simp [ray,large,revZ,swap,Settings.flip,Settings.δ,Settings.g,Settings.m,Settings.a,
    Settings.b,Settings.k]

lemma rev_t (a β : ℝ) : Tendsto revZ (𝓝 (ray a β)) (𝓝 (ray (-a) (-β))) := by
  rw [← rev_ray]
  exact (revZ_c (s := 1)).continuous.tendsto _

lemma outer_paths (β : ℝ) :
    ∀ᶠ z in 𝓝 (ray a β), Outer c z →
      b.OpenPath c (z.1,z.2.1,lFoot f z) ∧ b.OpenPath c (z.1,z.2.1.flip,rFoot g z) := by
  filter_upwards [(zoom_t a β).eventually (near f g)] with z hi ho
  obtain ⟨⟨hr,hm,ht,_⟩,hv⟩ := ho
  have he := (hi (mul_pos hr hm) ht).gates
  rw [← actual_zoom,height] at hv
  obtain ⟨hl,hu⟩ := he.domain.mp hv.passes
  refine ⟨⟨hr,hm,he.left.sign,?_⟩,⟨hr,hm,?_,?_⟩⟩
  · rw [largeEntry_eq];exact hl
  · rw [rFoot,revZ_zoom];exact he.right.sign
  rw [largeEntry_eq]
  change allowed b c (zoom (revZ z)).1 ((zoom (revZ z)).1.m*rFoot g z) 1
  rw [rFoot,revZ_zoom];exact hu

lemma log_cancel (hs : 0 < z.2.2) (hl : 0 < lFoot f z) (hr : 0 < rFoot g z) :
    logRatio c z.1 (lFoot f z) (rFoot g z) =
      (scaleD c z-1)*(log (g.U (zoom (revZ z)))-log (f.U (zoom z))) := by
  have hy : 0 < f.U (zoom z) := pos_of_mul_pos_right hl hs.le
  have hz : 0 < g.U (zoom (revZ z)) := pos_of_mul_pos_right hr hs.le
  rw [logRatio]
  change (scaleD c z-1)*log ((z.2.2*g.U (zoom (revZ z)))/(z.2.2*f.U (zoom z))) = _
  rw [mul_div_mul_left _ _ hs.ne',Real.log_div hz.ne' hy.ne']

lemma measure_eq (β : ℝ) :
    ∀ᶠ z in 𝓝 (ray a β), Outer c z →
      measure c z = gapCost f g z + correction f g z := by
  filter_upwards [(zoom_t a β).eventually (pair_near f g),outer_paths f g β] with z hh hp ho
  obtain ⟨h₁,h₂⟩ := hp ho
  obtain ⟨⟨hr,hm,ht,_⟩,hv⟩ := ho
  rw [← actual_zoom,height] at hv
  have he : measure c z = rawCost f g z +
      scaleD c z*(f.logRate (zoom z)-g.logRate (zoom (revZ z))) := by
    rw [measure,← actual_zoom,height,test f g (hh (mul_pos hr hm) ht) hv,rawCost]
    change _ = cost w c v (scaleD c z) (zoom (revZ z)).1 (g.L (zoom (revZ z))) -
      cost w c v (scaleD c z) (zoom z).1 (f.L (zoom z)) + _
    rw [revZ_zoom];rfl
  rw [he,gapCost,log_cancel f g ht h₁.2.2.1 h₂.2.2.1,correction,Leg.adjust,Leg.adjust,
    show scaleD c (revZ z) = scaleD c z from rfl]
  ring

end CrossZero.UpperArc.Equator
