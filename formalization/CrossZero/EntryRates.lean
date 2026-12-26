module

public import CrossZero.EntryTail

@[expose] public section

/-! Smooth speed and decay at the projected entrance, with no
division by the small parameter m. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Saddle

variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c y a k ε : ℝ} {p : Settings}
  {V : Foot → ℝ}

def dot (f : Foot → ℝ) (x : Foot) := x.2 * lastD f x

lemma dot_c {g : Foot → ℝ} {x : Foot} (h : ContDiffAt ℝ (n+1:ℕ) g x) :
    ContDiffAt ℝ n (dot g) x :=
  contDiffAt_snd.mul (lastD_smooth h)

@[simp] lemma dot_edge (f : Foot → ℝ) (p : Settings) : dot f (p,0) = 0 := by simp [dot]

namespace Chart
variable (b : Chart K n)

def speedIn (c : ℝ) (x : Foot) := b.pi (c,atFoot x)
def decayIn (c : ℝ) (x : Foot) := b.decay (c,atFoot x)
def correction (c : ℝ) (x : Foot) := piFactor b.A (c,atFoot x)

def L (c : ℝ) (V : Foot → ℝ) (x : Foot) :=
  b.decayIn c x + b.speedIn c x * (dot V x / V x)

lemma speedIn_c (c : ℝ) (hy : 0 ≤ y) : ContDiffAt ℝ (n+3:ℕ) (b.speedIn c) (p,y) :=
  b.pi_c.contDiffAt.comp _ (f := fun x => (c,atFoot x))
    (contDiffAt_const.prodMk (foot_c (by dsimp;linarith)))

lemma decayIn_c (c : ℝ) (hy : 0 ≤ y) : ContDiffAt ℝ (n+2:ℕ) (b.decayIn c) (p,y) :=
  b.decay_c.contDiffAt.comp _ (f := fun x => (c,atFoot x))
    (contDiffAt_const.prodMk (foot_c (by dsimp;linarith)))

lemma correction_c (c : ℝ) (hy : 0 ≤ y) : ContDiffAt ℝ (n+3:ℕ) (b.correction c) (p,y) :=
  (piFactor_c b.coefficients.smooth).contDiffAt.comp _ (f := fun x => (c,atFoot x))
    (contDiffAt_const.prodMk (foot_c (by dsimp;linarith)))

lemma speedIn_zero (c : ℝ) (hz : p.m*y = 0) : b.speedIn c (p,y) = c^2*p.g := by
  simp [speedIn,pi,drive,W,graph,value,pre,polynomial,BasePoint.u,atFoot,hz]

lemma decayIn_zero (c : ℝ) (hz : p.m*y = 0) :
    b.decayIn c (p,y) = 1-(2-1/(1+y))*(c^2*p.g) := by
  simp [decayIn,decay,rates,W,graph,value,pre,excess,polynomial,BasePoint.u,BasePoint.χ,atFoot,hz]

lemma speedIn_exact (c : ℝ) (p : Settings) (hy : 0 ≤ y) :
    b.speedIn c (p,y) = c^2*((p.m*y)^2 - p.b*(p.m*y) + p.g +
      c*p.δ*(p.m*y)^2*(p.m+p.m*y)*b.correction c (p,y)) := by
  by_cases h : p.m = 0
  · rw [b.speedIn_zero c (by rw [h,zero_mul])]
    simp [h]
  have h1 : 1+y ≠ 0 := by linarith
  have h2 : p.m+p.m*y ≠ 0 := by rw [← mul_one_add];exact mul_ne_zero h h1
  have hp : (atFoot (p,y)).physical := by
    change 1/(1+y) = p.m/(p.m+p.m*y)
    rw [← mul_one_add,div_mul_eq_div_div,div_self h]
  exact pi_factor b.A c hp h2

@[simp] lemma speedIn_base (c a k y : ℝ) : b.speedIn c (atLimit a k,y) = 0 := by
  rw [b.speedIn_zero c (by simp)]
  simp [atLimit,Settings.g]

@[simp] lemma decayIn_base (c a k y : ℝ) : b.decayIn c (atLimit a k,y) = 1 := by
  rw [b.decayIn_zero c (by simp)]
  simp [atLimit,Settings.g]

@[simp] lemma L_base (c a k y : ℝ) (V : Foot → ℝ) : b.L c V (atLimit a k,y) = 1 := by simp [L]

@[simp] lemma dot_speed_base (c a k y : ℝ) : dot (b.speedIn c) (atLimit a k,y) = 0 := by
  simp [dot,lastD]

lemma speed_edge (c : ℝ) (p : Settings) : b.speedIn c (p,0) = c^2*p.g :=
  b.speedIn_zero _ (mul_zero _)

lemma L_edge (c : ℝ) (V : Foot → ℝ) (p : Settings) :
    b.L c V (p,0) = 1-c^2*p.g := by
  rw [L,b.decayIn_zero c (mul_zero _),dot_edge]
  norm_num

lemma L_c (c : ℝ) (hy : 0 ≤ y) (hv : 0 < V (p,y))
    (hV : ContDiffAt ℝ (n+1:ℕ) V (p,y)) : ContDiffAt ℝ n (b.L c V) (p,y) :=
  ((b.decayIn_c c hy).of_le (by simp)).add (((b.speedIn_c c hy).of_le (by simp)).mul
    ((dot_c hV).div (hV.of_le (by simp)) hv.ne'))

end Chart
end CrossZero.Horizontal
