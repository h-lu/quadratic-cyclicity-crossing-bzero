module

public import CrossZero.BottomScale

@[expose] public section

/-! A joint finite-order extension to the face H=0. Its restriction
to the entire face is the leading quadratic, including at m=0,
y=0 and at a double zero of the quadratic. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal.Weight
open Saddle
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K (n+1)} {c r y : ℝ} {p : Settings}
  {V : Foot → ℝ} (w : Weight b N)

def reduced (c : ℝ) (V : Foot → ℝ) (x : Zoom) :=
  b.scaled c x / w.denominator c V (zoom x)

lemma reduced_eq (V : Foot → ℝ) (hc : 0 < c) (hr : 0 < r) (p : Settings)
    (hy : 0 ≤ y) :
    w.reduced c V (r,p,y) = w.reciprocal c ((c*r)^2) V (zoom (r,p,y)) := by
  rw [reduced,reciprocal,b.speed_scale _ _ _ hy,mul_div_cancel_left₀ _ (by positivity)]

lemma denominator_zero (hN : 0 < N) (c : ℝ) (p : Settings) (y : ℝ) (V : Foot → ℝ) :
    w.denominator c V (zoom (0,p,y)) = 1 := by
  have hP (t : ℝ) : b.speedIn c (p.stretch 0,t) = 0 := b.speed_zoom_zero _ _ _
  have hD : dot (b.speedIn c) (zoom (0,p,y)) = 0 := by simp [zoom,dot,lastD,hP]
  have hw : w.through c V (zoom (0,p,y)) = 0 := by
    simp [zoom,through,w.factor_zero hN (show (p.stretch 0).m = 0 by simp)]
  simp [denominator,slopeDen,Chart.L,hw,hD]

lemma reduced_zero (hN : 0 < N) (c : ℝ) (V : Foot → ℝ) (x : Foot) :
    w.reduced c V (0,x) = leading x := by
  rcases x with ⟨p,y⟩
  rw [reduced,b.scaled_zero,w.denominator_zero hN,div_one]

lemma reduced_edge (hN : 0 < N) (c r : ℝ) (V : Foot → ℝ) (p : Settings) :
    w.reduced c V (r,p,0) = p.g/(1-(c*r)^2*p.g) := by
  rw [reduced,zoom,w.denominator_edge hN]
  simp [Chart.scaled,leading,mul_pow,mul_assoc]

lemma reduced_c (hN : 0 < N) (hp : p.δ = 0) (e : Exit b c (atLimit p.a p.k))
    (h : 0 < w.normValue c (atLimit p.a p.k)) (hy : 0 ≤ y)
    (hv : 0 < V (atLimit p.a p.k,y))
    (hV : ContDiffAt ℝ (n+2:ℕ) V (atLimit p.a p.k,y)) :
    ContDiffAt ℝ n (w.reduced c V) (0,p,y) := by
  have hd := (w.denominator_near hN e h hy hv hV).self_of_nhds.2
  rw [← zoom_zero hp] at hd
  exact ((b.scaled_c c hy 0 p).of_le
    (by exact_mod_cast (show n ≤ n+1+3 by omega))).div
      (hd.2.comp _ (f := zoom) zoom_c.contDiffAt) hd.1.ne'

end CrossZero.Horizontal.Weight
