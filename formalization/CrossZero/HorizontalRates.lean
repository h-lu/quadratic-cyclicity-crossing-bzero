module

public import CrossZero.HorizontalPhysical

@[expose] public section

/-! Factorizations on the physical surface, uniform up to its
resolved corner. The smooth functions are defined off that surface. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber
variable {c t : ℝ} {y : BasePoint} {n : ℕ} {K : Set BasePoint}

def piFactor (A : Point → Plane) (x : Point) :=
  -gammaFactor A x * (tilt x.2 + x.2.1.k*x.2.χ^2*graph A x)

def decayFactor (A : Point → Plane) (x : Point) :=
  mix x.2 (correctionPair A x)*secant A (x.1,x.2,0)

lemma pi_factor (A : Point → Plane) (c : ℝ) (hy : y.physical) (hs : y.1.m+y.u ≠ 0) :
    drive A (c,y) = c^2*(polynomial y+c*y.1.δ*y.u^2*(y.1.m+y.u)*piFactor A (c,y)) := by
  unfold drive W piFactor
  dsimp only
  rw [graph_factor A _ hy hs,force]
  ring

lemma excess_factor (A : Point → Plane) (c : ℝ) (hy : y.physical) (hs : y.1.m+y.u ≠ 0) :
    excess A (c,y) = force c y * mix y (correctionPair A (c,y)) := by
  unfold excess mix force pre
  dsimp only
  rw [physical_mix y hy hs]
  ring

lemma decay_factor (A : Point → Plane) (c : ℝ) (hy : y.physical) (hs : y.1.m+y.u ≠ 0) :
    (rates A (c,y,0)).2 = 1-(2-y.χ)*drive A (c,y)+force c y * decayFactor A (c,y) := by
  dsimp [rates,drive,decayFactor]
  rw [excess_factor A _ hy hs,add_zero,mul_assoc]

lemma gammaFactor_c {A : Point → Plane} {r : ℕ∞ω} (ha : ContDiff ℝ r A) :
    ContDiff ℝ r (gammaFactor A) := by
  unfold gammaFactor mix BasePoint.χ
  fun_prop

lemma piFactor_c {A : Point → Plane} {r : ℕ∞ω} (ha : ContDiff ℝ r A) :
    ContDiff ℝ r (piFactor A) := by
  have hg := gammaFactor_c ha
  have hh := graph_c ha
  unfold piFactor tilt BasePoint.χ Settings.a Settings.k
  fun_prop

lemma decayFactor_c {A : Point → Plane} (ha : ContDiff ℝ (n+1:ℕ) A) :
    ContDiff ℝ n (decayFactor A) := by
  have hj := correction_c ha
  have hh := graph_c (ha.of_le (show (n:ℕ∞ω) ≤ ↑(n+1:ℕ) by exact_mod_cast Nat.le_succ n))
  have hs : (fun x : Point => secant A (x.1,x.2,0)) =
      (fun x => -tilt x.2-x.2.1.k*x.2.χ^2*(2*graph A x+0)) := rfl
  have hc : ContDiff ℝ n (fun x : Point => secant A (x.1,x.2,0)) := by
    rw [hs]
    unfold tilt Settings.a Settings.k BasePoint.χ
    fun_prop
  exact (show ContDiff ℝ n (fun x => mix x.2 (correctionPair A x)) by
    unfold mix BasePoint.χ; fun_prop).mul hc

lemma move_pos_iff (y : BasePoint) (t : ℝ) : 0 < (move (y,t)).u ↔ 0 < y.u :=
  mul_pos_iff_of_pos_right (Real.exp_pos _)

lemma move_physical_iff (y : BasePoint) (t : ℝ) (hm : 0 < y.1.m) (hu : 0 < y.u) :
    (move (y,t)).physical ↔ y.physical := by
  refine ⟨fun h => ?_,fun h => physical_move y h hm hu.le t⟩
  change y.χ/logistic y.χ t = y.1.m/(y.1.m+y.u*Real.exp t) at h
  have hh : 0 < y.1.m+y.u*Real.exp t := by positivity
  have he : logistic y.χ t ≠ 0 := by
    intro he
    rw [he,div_zero] at h
    exact (div_pos hm hh).ne h
  have heq := (div_eq_div_iff he hh.ne').mp h
  unfold logistic at heq
  apply (eq_div_iff (add_pos hm hu).ne').mpr
  apply mul_right_cancel₀ (Real.exp_pos t).ne'
  linear_combination heq

namespace Chart
variable (b : Chart K n)

def theta (x : State) := (b.B (subtract b.A x)).1
def tau (x : State) := (b.B (subtract b.A x)).2

lemma rect_eq (x : State) : b.rect x =
    (x.1,move (x.2.1,b.theta x),(x.2.2-graph b.A (x.1,x.2.1))*Real.exp (b.tau x)) := rfl

lemma rect_base (x : State) : (b.rect x).1 = x.1 ∧ (b.rect x).2.1.1 = x.2.1.1 :=
  ⟨rfl,rfl⟩

lemma theta_c : ContDiff ℝ (n+1:ℕ) b.theta :=
  (b.projection.smooth.comp (subtract_c b.coeff_c)).fst

lemma tau_c : ContDiff ℝ (n+1:ℕ) b.tau :=
  (b.projection.smooth.comp (subtract_c b.coeff_c)).snd

@[simp] lemma theta_zero (y : BasePoint) : b.theta (0,y,0) = 0 := by
  simp [theta,b.projection.on_base]

@[simp] lemma tau_zero (y : BasePoint) : b.tau (0,y,0) = 0 := by
  simp [tau,b.projection.on_base]

lemma rect_positive (x : State) : 0 < (b.rect x).2.1.u ↔ 0 < x.2.1.u :=
  move_pos_iff _ _

lemma rect_physical (x : State) (hm : 0 < x.2.1.1.m) (hu : 0 < x.2.1.u) :
    (b.rect x).2.1.physical ↔ x.2.1.physical := move_physical_iff _ _ hm hu

lemma pi_c : ContDiff ℝ (n+3:ℕ) b.pi := drive_c b.coefficients.smooth

lemma decay_c : ContDiff ℝ (n+2:ℕ) b.decay :=
  (rates_c (n := n+2) b.coefficients.smooth).snd.comp
    (f := fun x : Point => (x.1,x.2,0)) (by fun_prop)

@[simp] lemma pi_zero (y : BasePoint) : b.pi (0,y) = 0 := by simp [pi,drive,W]
@[simp] lemma decay_zero (y : BasePoint) : b.decay (0,y) = 1 := by simp [decay,rates_zero]

lemma decay_close (hk : IsCompact K) :
    ∀ᶠ c in 𝓝 (0:ℝ), ∀ y ∈ K, 1/2 < b.decay (c,y) ∧ b.decay (c,y) < 2 := by
  apply hk.eventually_forall_of_forall_eventually
  intro y _
  exact b.decay_c.continuous.continuousAt.eventually (Ioo_mem_nhds
    (by rw [decay_zero];norm_num) (by rw [decay_zero];norm_num))

end Chart
end CrossZero.Horizontal
