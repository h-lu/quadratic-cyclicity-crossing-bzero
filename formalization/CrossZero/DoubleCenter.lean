module

public import CrossZero.DoubleDivision
public import CrossZero.OrdinaryCoordinates

@[expose] public section

/-! The adjusted centre coordinates keep a/√(1−B) fixed while
varying both defects. The third variable is measured from the
chosen cut, so a single slope computation works at any exit. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Center Defect Fiber
open Saddle (lastD lastD_eq lastD_smooth)
open Peak (atTime adjustTime)
variable {A G c e a m n σ t s y l r k : ℝ} {x : Data} {p : Settings} {z : Zoom}

def withAngle (x : Data) (a : ℝ) : Data :=
  (((((x.1.1.1.1),a),x.1.1.2),x.1.2),x.2)

def factor (c : ℝ) (x : Data) := J c (zoom (chartZ c x)).1
def phase (c : ℝ) (x : Data) := withAngle x (x.1.1.1.2 * factor c x)
def unphase (c : ℝ) (x : Data) := withAngle x (x.1.1.1.2 / factor c x)
def position (c e : ℝ) (x : Data) :=
  atTime (chartZ c (phase c x)) (e+x.1.1.1.1.2)

@[simp] lemma factor0 (c s G A : ℝ) : factor c (originD s G A) = 1 := by
  rw [factor,originD,chartZ_origin,zoom_zero (show (profile 2 1 G A).δ = 0 from rfl)]
  exact J_ref c 2

@[simp] lemma phase0 (c s G A : ℝ) : phase c (originD s G A) = originD s G A := by
  rw [phase,factor0,mul_one];rfl

@[simp] lemma position0 (c e s G A : ℝ) : position c e (originD s G A) =
    (0,profile 2 1 G A,e+s) := by
  rw [position,phase0,originD,chartZ_origin];rfl

@[simp] lemma position_time (c e : ℝ) (x : Data) (t : ℝ) :
    position c e (adjustTime x t) = atTime (position c e x) (e+t) := rfl

lemma factor_c (c G A : ℝ) (n : ℕ) : ContDiffAt ℝ n (factor c) (originD 0 G A) := by
  have hs := (zoom_c (s := n)).contDiffAt.comp (originD 0 G A) (f := chartZ c)
    (chartZ_c _ _ _ _ _ _ n)
  have he : (zoom (chartZ c (originD 0 G A))).1 = Equator.ref 2 := by
    rw [originD,chartZ_origin,zoom_zero (show (profile 2 1 G A).δ = 0 from rfl)];rfl
  have hh := J_c c 2 n
  rw [← he] at hh
  exact hh.comp _ (f := fun x => (zoom (chartZ c x)).1) hs.fst

lemma phase_c (c G A : ℝ) (n : ℕ) : ContDiffAt ℝ n (phase c) (originD 0 G A) := by
  have hi := factor_c c G A n
  unfold phase withAngle;fun_prop

lemma position_c (c e G A : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (position c e) (originD 0 G A) := by
  have he : ContDiffAt ℝ n (chartZ c) (phase c (originD 0 G A)) := by
    rw [phase0];exact chartZ_c _ _ _ _ _ _ _
  have hf := he.comp _ (f := phase c) (phase_c c G A n)
  exact Peak.atTime_c.contDiffAt.comp (originD 0 G A)
    (f := fun x : Data => (chartZ c (phase c x),e+x.1.1.1.1.2))
    (hf.prodMk (contDiffAt_const.add contDiffAt_fst.fst.fst.fst.snd))

lemma position_t (c e G A : ℝ) : Tendsto (position c e) (𝓝 (originD 0 G A))
    (𝓝 ((0:ℝ),profile 2 1 G A,e)) := by
  simpa only [position0,add_zero] using (position_c c e G A 1).continuousAt.tendsto

lemma factor_pos (c G A : ℝ) : ∀ᶠ x in 𝓝 (originD 0 G A), 0 < factor c x :=
  (factor_c c G A 1).continuousAt.eventually (lt_mem_nhds (by simp))

lemma unphase_t (c G A : ℝ) :
    Tendsto (unphase c) (𝓝 (originD 0 G A)) (𝓝 (originD 0 G A)) := by
  have hi := (factor_c c G A 1).continuousAt
  have hh : ContinuousAt (unphase c) (originD 0 G A) := by
    unfold unphase withAngle
    fun_prop (disch := simp)
  have hz : unphase c (originD 0 G A) = originD 0 G A := by
    rw [unphase,factor0,div_one];rfl
  simpa only [hz] using hh.tendsto

lemma position_unphase (c e : ℝ) (hf : 0 < factor c x) :
    position c e (unphase c x) = atTime (chartZ c x) (e+x.1.1.1.1.2) := by
  have he : factor c (unphase c x) = factor c x := rfl
  rw [position,phase,he,show (unphase c x).1.1.1.2 = x.1.1.1.2 / factor c x from rfl,
    div_mul_cancel₀ _ hf.ne']
  rfl

lemma position_angle (hf : 0 < factor c x) (e : ℝ) :
    tilt c (Patch.focus (position c e x)).1 = -x.1.1.1.2 := by
  change -(x.1.1.1.2*factor c x)/factor c x = _
  rw [neg_div,mul_div_cancel_right₀ _ hf.ne']

end CrossZero.UpperArc.Double
