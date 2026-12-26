module

public import CrossZero.EulerKernel
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-! Joint finite smoothness at zero of a high power with variable exponent. -/
noncomputable section
open Filter Topology Asymptotics Real
open scoped ContDiff
namespace CrossZero.Saddle

theorem flat_product {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {a : E → ℝ} {b : E → F}
    (ha : DifferentiableAt ℝ a x) (ha0 : a x = 0) (hb : Tendsto b (𝓝 x) (𝓝 0)) :
    HasFDerivAt (𝕜 := ℝ) (fun y => a y • b y) 0 x := by
  have ha' : a =O[𝓝 x] fun y => y-x := by
    simpa only [ha0, sub_zero] using ha.isBigO_sub
  have h := ha'.norm_right.smul_isLittleO ((isLittleO_one_iff ℝ).mpr hb)
  rw [hasFDerivAt_iff_isLittleO]
  simp only [smul_eq_mul,mul_one] at h
  simpa [ha0] using h.of_norm_right

def powerLog (i : ℕ) (z : ℝ × ℝ) := (max z.1 0)^z.2 * (log z.1)^i

lemma powerLog_pos (i : ℕ) {z : ℝ × ℝ} (h : 0 < z.1) :
    powerLog i z = z.1^z.2 * (log z.1)^i := by rw [powerLog,max_eq_left h.le]

lemma powerLog_neg (i : ℕ) {z : ℝ × ℝ} (h : z.1 ≤ 0) (ha : 0 < z.2) :
    powerLog i z = 0 := by rw [powerLog,max_eq_right h,Real.zero_rpow ha.ne',zero_mul]

lemma powerLog_cont (i : ℕ) {x : ℝ × ℝ} (h : (i:ℝ) < x.2) : ContinuousAt (powerLog i) x := by
  have hc : ContinuousAt (fun z : ℝ × ℝ => (max z.1 0)^(z.2-i)) x :=
    (continuousAt_fst.max continuousAt_const).rpow (continuousAt_snd.sub continuousAt_const)
      (Or.inr (sub_pos.mpr h))
  have hm : ContinuousAt (fun z : ℝ × ℝ => (max z.1 0)*log (max z.1 0)) x :=
    continuous_mul_log.continuousAt.comp (continuousAt_fst.max continuousAt_const)
  apply (hc.mul (hm.pow i)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds h)] with z hz
  rcases le_or_gt z.1 0 with h'|h'
  · have hp : 0 < z.2 := lt_of_le_of_lt (Nat.cast_nonneg _) hz
    simp [powerLog_neg i h' hp,max_eq_right h',Real.zero_rpow (sub_pos.mpr hz).ne']
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [powerLog_pos _ h', max_eq_left h'.le, mul_pow, ← mul_assoc,
    ← Real.rpow_natCast z.1 i, ← Real.rpow_add h', sub_add_cancel]

def pLogD (i : ℕ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (z.2 * powerLog i (z.1,z.2-1) + i * powerLog (i-1) (z.1,z.2-1)) •
    ContinuousLinearMap.fst ℝ ℝ ℝ +
  powerLog (i+1) z • ContinuousLinearMap.snd ℝ ℝ ℝ

set_option maxHeartbeats 600000 in
lemma powerLog_deriv (i : ℕ) {x : ℝ × ℝ} (h : (i:ℝ)+1 < x.2) :
    HasFDerivAt (powerLog i) (pLogD i x) x := by
  have ha : 0 < x.2-1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hh : 0 < x.2 := by linarith
  rcases lt_or_ge 0 x.1 with hr|hr
  · have hd := (Real.hasStrictFDerivAt_rpow_of_pos x hr).hasFDerivAt.mul
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).log hr.ne' |>.pow i)
    apply HasFDerivAt.congr_of_eventuallyEq _ (show powerLog i =ᶠ[𝓝 x]
        ((fun y : ℝ × ℝ => y.1^y.2) * fun y => (log y.1)^i) from
      (continuousAt_fst.eventually (lt_mem_nhds hr)).mono fun _ h' => powerLog_pos i h')
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp only [pLogD, powerLog_pos (i+1) hr,
      powerLog_pos i (z := (x.1,x.2-1)) hr, powerLog_pos (i-1) (z := (x.1,x.2-1)) hr,
      add_apply,smul_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',smul_eq_mul, pow_succ, Real.rpow_sub_one hr.ne']
    ring
  have hz : pLogD i x = 0 := by
    rw [pLogD,powerLog_neg (i+1) hr hh,
      powerLog_neg i (z := (x.1,x.2-1)) hr ha,
      powerLog_neg (i-1) (z := (x.1,x.2-1)) hr ha]
    simp
  rw [hz]
  rcases hr.eq_or_lt with hx|hx
  · have hc := powerLog_cont i (x := (x.1,x.2-1)) (by dsimp; linarith)
    have ht : Tendsto (fun z : ℝ × ℝ => powerLog i (z.1,z.2-1)) (𝓝 x) (𝓝 0) := by
      rw [← powerLog_neg i (z := (x.1,x.2-1)) hr ha]
      exact hc.comp (x := x) (f := fun z : ℝ × ℝ => (z.1,z.2-1)) (by fun_prop)
    apply (flat_product differentiableAt_fst hx ht).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds (by linarith : 1 < x.2))]
      with z hz
    rw [smul_eq_mul]
    rcases le_or_gt z.1 0 with hn|hp
    · rw [powerLog_neg i hn (by linarith),
        powerLog_neg i (z := (z.1,z.2-1)) hn (by dsimp; linarith),mul_zero]
    rw [powerLog_pos i hp,powerLog_pos i (z := (z.1,z.2-1)) hp,
      Real.rpow_sub_one hp.ne']
    field_simp
  · apply (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hx),
      continuousAt_snd.eventually (lt_mem_nhds hh)] with z hz h'
    exact powerLog_neg _ hz.le h'

theorem powerLog_smooth (n i : ℕ) {x : ℝ × ℝ} (h : (i:ℝ)+n < x.2) :
    ContDiffAt ℝ n (powerLog i) x := by
  induction n generalizing i x with
  | zero =>
    rw [Nat.cast_zero] at *
    refine contDiffAt_zero.mpr ⟨{z | (i:ℝ) < z.2},
      continuousAt_snd.preimage_mem_nhds (lt_mem_nhds (by simpa using h)), ?_⟩
    exact fun z hz => (powerLog_cont _ hz).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ] at *
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨pLogD i,⟨{z | (i:ℝ)+1 < z.2},
      continuousAt_snd.preimage_mem_nhds (lt_mem_nhds (show (i:ℝ)+1 < x.2 by linarith [Nat.cast_nonneg (α := ℝ) n])),
      fun z hz => powerLog_deriv _ hz⟩,?_⟩
    have hτ : ContDiffAt ℝ n (fun z : ℝ × ℝ => (z.1,z.2-1)) x := by fun_prop
    have h1 := (ih i (x := (x.1,x.2-1)) (by dsimp; linarith)).comp x (f := fun z : ℝ × ℝ => (z.1,z.2-1)) hτ
    have h2 := (ih (i-1) (x := (x.1,x.2-1)) (by
      have hm : ((i-1:ℕ):ℝ) ≤ i := by exact_mod_cast Nat.sub_le i 1
      dsimp; linarith)).comp x (f := fun z : ℝ × ℝ => (z.1,z.2-1)) hτ
    have h3 := ih (i+1) (x := x) (by push_cast; linarith)
    exact (((contDiffAt_snd.mul h1).add (contDiffAt_const.mul h2)).smul
      contDiffAt_const).add (h3.smul contDiffAt_const)

theorem high_power (n : ℕ) {x : ℝ × ℝ} (h : (n:ℝ) < x.2) :
    ContDiffAt ℝ n (fun z : ℝ × ℝ => (max z.1 0)^z.2) x := by
  have he : powerLog 0 = (fun z : ℝ × ℝ => (max z.1 0)^z.2) := by ext z; simp [powerLog]
  rw [← he]
  exact powerLog_smooth n 0 (by simpa using h)

end CrossZero.Saddle
