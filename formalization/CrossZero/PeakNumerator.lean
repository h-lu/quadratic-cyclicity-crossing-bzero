module

public import CrossZero.PeakReduction

@[expose] public section

/-! Decompose the exact logarithmic numerator in the two powers
without division by a signed endpoint value. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

variable (f : Shot w c v a J) (g : Shot w c v (-a) J)

def W (z : Zoom) := g.delta (revZ z) - f.delta z

def numerator (z : Zoom) :=
  g.powZ (revZ z)*g.unit (revZ z)*f.reduced z - f.powZ z*f.unit z*g.reduced (revZ z)
    + scaleD c z * W f g z * g.reduced (revZ z)*f.reduced z

def mixed (z : Zoom) :=
  g.unit (revZ z)*f.shift z - f.unit z*g.shift (revZ z)
    + scaleD c z*W f g z*g.shift (revZ z)*f.shift z

def coeffR (z : Zoom) := g.unit (revZ z) + scaleD c z*W f g z*g.shift (revZ z)
def coeffL (z : Zoom) := f.unit z - scaleD c z*W f g z*f.shift z

lemma expand (z : Zoom) :
    numerator f g z =
      g.powZ (revZ z)*f.endpoint z*coeffR f g z -
      f.powZ z*g.endpoint (revZ z)*coeffL f g z +
      scaleD c z*W f g z*g.endpoint (revZ z)*f.endpoint z +
      g.powZ (revZ z)*f.powZ z*mixed f g z := by
  rw [numerator,f.decompose,g.decompose,coeffR,coeffL,mixed];ring

lemma W_zero (r : ℝ) (p : Settings) :
    W f g (r,p,0) = gap f g (p.stretch r) := by
  rw [W,Shot.delta,revZ_zoom,Shot.delta]
  simp [zoom,swap,gap]

variable (hd : p.δ = 0) (hk : p.k = -1)
variable (i : Shot w c v p.a J) (j : Shot w c v (-p.a) J)
include hd hk in
lemma W_c : ContDiffAt ℝ 6 (W i j) (0,p,0) := by
  have hr := Shot.delta_c (p := p.flip) (by simp [hd]) (by simp [hk]) j
  exact (hr.comp _ (f := revZ) revZ_c.contDiffAt).sub (Shot.delta_c hd hk i)

include hd hk in
lemma coeffs_c : ContDiffAt ℝ 6 (coeffR i j) (0,p,0) ∧
    ContDiffAt ℝ 6 (coeffL i j) (0,p,0) ∧ ContDiffAt ℝ 6 (mixed i j) (0,p,0) := by
  have h₁ := (Shot.unit_c hd hk i).of_le (by norm_num : (6:ℕ∞ω) ≤ 7)
  have h₂ := (Shot.shift_c hd hk i).of_le (by norm_num : (6:ℕ∞ω) ≤ 7)
  have h₃ := ((Shot.unit_c (p := p.flip) (by simp [hd]) (by simp [hk]) j).of_le
    (by norm_num : (6:ℕ∞ω) ≤ 7)).comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  have h₄ := ((Shot.shift_c (p := p.flip) (by simp [hd]) (by simp [hk]) j).of_le
    (by norm_num : (6:ℕ∞ω) ≤ 7)).comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  have h₅ := (scaleD_c c).contDiffAt.mul (W_c hd hk i j)
  exact ⟨h₃.add (h₅.mul h₄),h₁.sub (h₅.mul h₂),
    ((h₃.mul h₂).sub (h₁.mul h₄)).add ((h₅.mul h₄).mul h₂)⟩

namespace Both
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable (h : Both f g (zoom z))
include h

lemma product_pos (hr : 0 < z.1) : 0 < g.reduced (revZ z)*f.reduced z :=
  mul_pos (g.reduced_pos (z := revZ z) hr (by rw [revZ_zoom];exact h.right))
    (f.reduced_pos hr h.left)

lemma numerator_eq (hr : 0 < z.1) :
    deriv ((field c z).D (scaleD c z)) (f.top (zoom z)) * (g.reduced (revZ z)*f.reduced z) =
      numerator f g z * Shot.factor (J := J) (c := c) (zoom z) := by
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hr) _
  have h₁ := h.left.P_pos hd
  have h₂ := h.right.P_pos hd
  have he : g.reduced (revZ z) = g.P (scaleD c z) (swap (zoom z)) := by
    rw [g.P_eq (z := revZ z) hr (by rw [revZ_zoom];exact h.right),revZ_zoom]
    rfl
  rw [← actual_zoom,(h.gradient hd).deriv,numerator,f.P_eq hr h.left,he,W]
  simp only [Shot.gradient,Shot.speed,Shot.delta,Shot.powZ,Shot.unit,revZ_zoom]
  field_simp
  ring

lemma numerator_sign (hr : 0 < z.1) :
    ∃ d > 0, deriv ((field c z).D (scaleD c z)) (f.top (zoom z)) = d*numerator f g z := by
  have hp := h.product_pos hr
  refine ⟨Shot.factor (J := J) (c := c) (zoom z)/(g.reduced (revZ z)*f.reduced z),
    div_pos h.left.factor_pos hp,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne',h.numerator_eq hr,mul_comm]

end Both
end CrossZero.UpperArc.Peak
