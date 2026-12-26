module

public import CrossZero.ReciprocalIdentity

@[expose] public section

/-! Change only the parameters, keeping the same projection and
outlet. The larger scale is H = c r, the height scale h = H m.
The reduced coefficient p.b is the physical coefficient divided
by H, hence minus the paper's barred c for the left passage. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c d r y : ℝ} {p : Settings}

def Settings.stretch (p : Settings) (r : ℝ) : Settings :=
  ((r*p.m,p.a),(p.k,r*p.b),(r^2*p.g,p.δ))

@[simp] lemma Settings.stretch_m (p : Settings) (r : ℝ) : (p.stretch r).m = r*p.m := rfl
@[simp] lemma Settings.stretch_b (p : Settings) (r : ℝ) : (p.stretch r).b = r*p.b := rfl
@[simp] lemma Settings.stretch_g (p : Settings) (r : ℝ) : (p.stretch r).g = r^2*p.g := rfl
@[simp] lemma Settings.stretch_drift (p : Settings) (r : ℝ) : (p.stretch r).δ = p.δ := rfl

lemma Settings.stretch_real (p : Settings) (c r : ℝ) :
    (p.stretch r).actual c = p.actual (c*r) := by
  simp only [actual,stretch_m,stretch_b,stretch_g,stretch_drift,mul_pow,mul_assoc]
  rfl

lemma Settings.stretch_zero (h : p.δ = 0) : p.stretch 0 = atLimit p.a p.k := by
  simp [stretch,h,atLimit]

abbrev Zoom := ℝ × Foot
def zoom (x : Zoom) : Foot := (x.2.1.stretch x.1,x.2.2)
def leading (x : Foot) := (x.1.m*x.2)^2-x.1.b*(x.1.m*x.2)+x.1.g

@[fun_prop] lemma zoom_c {s : ℕ∞ω} : ContDiff ℝ s zoom := by
  unfold zoom Settings.stretch Settings.m Settings.a Settings.b Settings.k Settings.g Settings.δ
  fun_prop

@[fun_prop] lemma leading_c {s : ℕ∞ω} : ContDiff ℝ s leading := by
  unfold leading Settings.m Settings.b Settings.g
  fun_prop

lemma zoom_zero (h : p.δ = 0) (y : ℝ) : zoom (0,p,y) = (atLimit p.a p.k,y) := by
  simp [zoom,Settings.stretch_zero h]

namespace Chart
variable (b : Chart K n)

def scaled (c : ℝ) (x : Zoom) :=
  let z := x.2
  leading z + c*x.1*z.1.δ*(z.1.m*z.2)^2*(z.1.m+z.1.m*z.2)*b.correction c (zoom x)

@[simp] lemma scaled_zero (c : ℝ) (x : Foot) : b.scaled c (0,x) = leading x := by simp [scaled]

lemma speed_scale (c r : ℝ) (p : Settings) (hy : 0 ≤ y) :
    b.speedIn c (zoom (r,p,y)) = (c*r)^2*b.scaled c (r,p,y) := by
  rw [zoom,b.speedIn_exact _ _ hy]
  simp only [scaled,leading,zoom,Settings.stretch_m,Settings.stretch_g,
    Settings.stretch_b,Settings.stretch_drift]
  ring

lemma scaled_c (c : ℝ) (hy : 0 ≤ y) (r : ℝ) (p : Settings) :
    ContDiffAt ℝ (n+3:ℕ) (b.scaled c) (r,p,y) := by
  have hc := (b.correction_c c hy (p := p.stretch r)).comp (r,p,y) (f := zoom) zoom_c.contDiffAt
  unfold scaled
  dsimp only
  unfold Settings.m Settings.δ
  fun_prop

@[simp] lemma speed_zoom_zero (c : ℝ) (p : Settings) (y : ℝ) :
    b.speedIn c (zoom (0,p,y)) = 0 := by
  rw [zoom,b.speedIn_zero c (by simp)]
  simp

@[simp] lemma decay_zoom_zero (c : ℝ) (p : Settings) (y : ℝ) :
    b.decayIn c (zoom (0,p,y)) = 1 := by
  rw [zoom,b.decayIn_zero c (by simp)]
  simp

end Chart
end CrossZero.Horizontal
