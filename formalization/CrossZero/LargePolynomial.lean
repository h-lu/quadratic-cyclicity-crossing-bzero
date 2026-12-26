module

public import CrossZero.OrdinaryTheorem

@[expose] public section

/-! The larger coefficient scale, normalized to g=1. The quadratic
then has the same coefficients after inversion, which gives a
regular primitive at each end and a single explicit logarithm. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CrossZero.Horizontal
variable {p : Settings} {r u ρ t : ℝ}

lemma scaled_margin (u r : ℝ) (hg : p.g = 1) (hb : |p.b| ≤ 2-2*ρ) :
    ρ*(u^2+r^2) ≤ quadratic (p.stretch r) u := by
  have h : p.b*(r*u) ≤ |p.b| *((u^2+r^2)/2) := by
    calc
      _ ≤ |p.b*(r*u)| := le_abs_self _
      _ = |p.b| * |r*u| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [sq_nonneg (r+u)],
        by nlinarith [sq_nonneg (r-u)]⟩) (abs_nonneg _)
  simp only [quadratic,Settings.stretch_b,Settings.stretch_g,hg]
  nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ u^2+r^2 by positivity)]

lemma self_dual (p : Settings) (hg : p.g = 1) : dual p = quadratic p := by
  ext t
  simp only [dual,quadratic,hg]
  ring

lemma unrestricted_pos (hg : p.g = 1) (hb : |p.b| < 2) (u : ℝ) : 0 < quadratic p u := by
  have hρ : 0 < (2-|p.b|)/2 := by linarith
  have hx := scaled_margin u 1 hg (ρ := (2-|p.b|)/2) (by linarith)
  have he : p.stretch 1 = p := by simp [Settings.stretch,Settings.m,Settings.a,Settings.b,
    Settings.g,Settings.k,Settings.δ]
  rw [he] at hx
  exact lt_of_lt_of_le (by positivity) hx

def arcRate (p : Settings) (s : ℝ) := p.b/dual p s
def arc (p : Settings) (u : ℝ) := ∫ s in (0:ℝ)..u, arcRate p s
def angle (p : Settings) := arc p 1
def cap (p : Settings) (u : ℝ) := arc p u - initial p u

lemma arc_c (n : ℕ) (ht : 0 ≤ t) (hp : ∀ s ∈ Icc (0:ℝ) t, 0 < dual p s) :
    ContDiffAt ℝ n (fun x : Foot => arc x.1 x.2) (p,t) := by
  apply Saddle.primitive_local (g := fun x : Foot => arcRate x.1 x.2)
  rw [uIcc_of_le ht]
  intro s hs
  exact contDiffAt_fst.snd.fst.snd.div
    (show ContDiffAt ℝ n (fun x : Foot => dual x.1 x.2) (p,s) by
      unfold dual Settings.b Settings.g;fun_prop) (hp _ hs).ne'

lemma angle_c (n : ℕ) (hg : p.g = 1) (hb : |p.b| < 2) :
    ContDiffAt ℝ n angle p := by
  have hp : ∀ s ∈ Icc (0:ℝ) 1, 0 < dual p s := by
    rw [self_dual p hg]
    exact fun s _ => unrestricted_pos hg hb s
  exact (arc_c n zero_le_one hp).comp p (f := fun z => (z,(1:ℝ)))
    (contDiffAt_id.prodMk contDiffAt_const)

@[simp] lemma initial_zero (p : Settings) : initial p 0 = 0 := by simp [initial]
@[simp] lemma arc_zero (p : Settings) : arc p 0 = 0 := by simp [arc]
@[simp] lemma cap_zero (p : Settings) : cap p 0 = 0 := by simp [cap]

lemma cap_zero_c (n : ℕ) (p : Settings) :
    ContDiffAt ℝ n (fun x : Foot => cap x.1 x.2) (p,0) :=
  (arc_c n le_rfl (by simp [dual])).sub (initial_zero_c n p)

end CrossZero.Horizontal
