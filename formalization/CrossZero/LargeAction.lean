module

public import CrossZero.LargePrimitive

@[expose] public section

/-! Keep both log m and log y outside the smooth part. No lower
bound on either variable is needed. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {r y c M : ℝ} {p : Settings}

def largePart (c : ℝ) (x : Zoom) :=
  angle x.2.1-cap x.2.1 (x.2.1.m*x.2.2)-initial x.2.1 x.1 -
    (c*x.1)^2*(Real.log (x.1*x.2.1.m+1)-Real.log (1+x.2.2))

def largeLog (c r m y : ℝ) := commonLog c r + (2*(c*r)^2-1)*Real.log m +
  ((c*r)^2-1)*Real.log y

lemma largePart_zero (c : ℝ) (hm : p.m = 0) (y : ℝ) :
    largePart c (0,p,y) = angle p := by simp [largePart,hm]

lemma largePart_c (c : ℝ) (hm : p.m = 0) (hg : p.g = 1) (hb : |p.b| < 2)
    (hy : 0 ≤ y) (n : ℕ) : ContDiffAt ℝ n (largePart c) (0,p,y) := by
  have hv := (angle_c n hg hb).comp ((0:ℝ),p,y) (f := fun x : Zoom => x.2.1) contDiffAt_snd.fst
  have hi := (initial_zero_c n p).comp ((0:ℝ),p,y)
    (f := fun x : Zoom => (x.2.1,x.1)) (contDiffAt_snd.fst.prodMk contDiffAt_fst)
  have hp : ContDiffAt ℝ n (fun x : Foot => cap x.1 x.2) (p,p.m*y) := by
    rw [hm,zero_mul];exact cap_zero_c n p
  have hh := hp.comp ((0:ℝ),p,y) (f := fun x : Zoom => (x.2.1,x.2.1.m*x.2.2))
    (by unfold Settings.m;fun_prop)
  have hl : ContDiffAt ℝ n (fun x : Zoom => Real.log (x.1*x.2.1.m+1)-Real.log (1+x.2.2))
      (0,p,y) := by
    unfold Settings.m
    fun_prop (disch := simp <;> linarith)
  exact ((hv.sub hh).sub hi).sub (((contDiffAt_const.mul contDiffAt_fst).pow 2).mul hl)

lemma large_logs (hm : 0 < p.m) (hr : 0 < r) (hy : 0 < y) :
    logarithms (p.stretch r) (r*(p.m*y)) =
      Real.log (r*p.m+1) - Real.log (1+y) - 2*Real.log r - 2*Real.log p.m - Real.log y := by
  rw [logarithms,Settings.stretch_m,← mul_assoc r p.m y,← mul_one_add,
    Real.log_mul (mul_pos hr hm).ne' hy.ne',
    Real.log_mul (mul_pos hr hm).ne' (by positivity : 1+y ≠ 0),Real.log_mul hr.ne' hm.ne']
  ring

lemma Chart.large_split (b : Chart K n) (c : ℝ) (hg : p.g = 1) (hb : |p.b| < 2)
    (hm : 0 < p.m) (hr : r ∈ Ioc (0:ℝ) 1) (hz : p.m*y ∈ Ioc (0:ℝ) 1) :
    (c*r)^2*b.cost c (p.stretch r) (r*(p.m*y)) 1 =
    largePart c (r,p,y)+largeLog c r p.m y+b.error c r (p.stretch r) (r*(p.m*y)) := by
  have hy := pos_of_mul_pos_right hz.1 hm.le
  rw [error,large_action hg hb hr hz,large_logs hm hr.1 hy,Real.log_mul hm.ne' hy.ne']
  dsimp only [largePart,largeLog,commonLog]
  ring

end CrossZero.Horizontal
