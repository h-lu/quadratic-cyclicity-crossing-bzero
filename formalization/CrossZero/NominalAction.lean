module

public import CrossZero.StopTheorem

@[expose] public section

/-! An elementary comparison primitive obtained by suppressing
the odd coefficient of the normalized quadratic. Its value at
the moving entrance cancels both large logarithms exactly. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
variable {c u r m y : ℝ} {p : Settings}

def reference (c r m u : ℝ) :=
  Real.log u - Real.log (u^2+r^2)/2 - (c*r)^2*(Real.log u+Real.log (m+u))

def nominal (c r : ℝ) (p : Settings) (u : ℝ) :=
  r^2/(u*(u^2+r^2)) - (c*r)^2*logRate p u

lemma reference_deriv (c r : ℝ) (hm : 0 < p.m) (hu : 0 < u) :
    HasDerivAt (reference c r p.m) (nominal c r p u) u := by
  have h := hasDerivAt_id' u
  have hd := h.log hu.ne'
  have hq := (((h.pow 2).add_const (r^2)).log (by simpa using
    (show u^2+r^2 ≠ 0 by positivity))).div_const 2
  have hh := (hd.add ((h.const_add p.m).log (add_pos hm hu).ne')).const_mul ((c*r)^2)
  refine ((hd.sub hq).sub hh).congr_deriv ?_
  rw [nominal,logRate]
  simp only [Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1 = 1 from rfl,pow_one]
  field_simp
  ring

def offset (c : ℝ) (x : Zoom) :=
  -Real.log ((x.2.1.m*x.2.2)^2+1)/2 - (c*x.1)^2*Real.log (1+x.2.2)

def outletRef (c : ℝ) (x : Zoom) := reference c x.1 (x.1*x.2.1.m) 1

def cutRef (c : ℝ) (x : Zoom) :=
  Real.log (1/4)-Real.log ((1/4)^2+1)/2-commonLog c x.1 -
    (c*x.1)^2*(Real.log (1/4)+Real.log (x.2.1.m+1/4))

lemma reference_scale (c m : ℝ) (hr : 0 < r) (hy : 0 < y) (hs : 0 < m+y) :
    reference c r (r*m) (r*y) =
      Real.log y-Real.log (y^2+1)/2-commonLog c r-(c*r)^2*(Real.log y+Real.log (m+y)) := by
  rw [reference,mul_pow,← mul_add_one,← mul_add,
    Real.log_mul hr.ne' hy.ne',Real.log_mul hr.ne' hs.ne',Real.log_mul
      (by positivity : r^2 ≠ 0) (by positivity : y^2+1 ≠ 0),Real.log_pow,commonLog]
  push_cast
  ring

lemma reference_entrance (c : ℝ) (hr : 0 < r) (hm : 0 < p.m) (hy : 0 < y) :
    reference c r (r*p.m) (r*(p.m*y)) =
      -largeLog c r p.m y+offset c (r,p,y) := by
  rw [reference_scale c p.m hr (mul_pos hm hy) (by positivity),← mul_one_add,
    Real.log_mul hm.ne' hy.ne',Real.log_mul hm.ne' (by positivity : 1+y ≠ 0)]
  dsimp only [offset,largeLog]
  ring

lemma reference_cut (c : ℝ) (hr : 0 < r) (hm : 0 < p.m) (y : ℝ) :
    reference c r (r*p.m) (r*(1/4)) = cutRef c (r,p,y) :=
  reference_scale c p.m hr (by norm_num) (by positivity)

lemma offset_c (c : ℝ) (p : Settings) (hy : 0 ≤ y) :
    ContinuousAt (offset c) (0,p,y) := by
  unfold offset Settings.m
  fun_prop (disch := dsimp;first | positivity | linarith)

lemma outletRef_c (c : ℝ) (p : Settings) (y : ℝ) :
    ContinuousAt (outletRef c) (0,p,y) := by
  unfold outletRef reference Settings.m
  fun_prop (disch := norm_num)

lemma cutRef_c (c : ℝ) (hm : p.m = 0) (y : ℝ) :
    ContinuousAt (cutRef c) (0,p,y) := by
  have hh := commonLog_c c
  have hp : ContinuousAt (fun x : Zoom => x.2.1.m) (0,p,y) := by unfold Settings.m;fun_prop
  have hg := (hp.add (continuousAt_const (y := (1/4:ℝ)))).log
    (by norm_num [hm] : p.m+1/4 ≠ 0)
  unfold cutRef
  exact (continuousAt_const.sub (hh.continuousAt.comp continuousAt_fst)).sub
    (((continuousAt_const.mul continuousAt_fst).pow 2).mul (continuousAt_const.add hg))

end CrossZero.Horizontal
