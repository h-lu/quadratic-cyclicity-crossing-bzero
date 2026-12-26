module

public import CrossZero.HorizontalDrift
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-! Smooth attenuation across stops. Instead of differentiating a
potentially unbounded integral, solve a transport equation on the
whole resolved box. The source starts beyond the fixed exit. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber

def ramp (x : Point) := Real.smoothTransition (x.2.u-1)

lemma ramp_c (n : ℕ) : ContDiff ℝ n ramp :=
  ((Real.smoothTransition.contDiff (n := (⊤:ℕ∞))).of_le (by simp)).comp (f := fun x : Point => x.2.u-1)
    (contDiff_snd.snd.fst.sub contDiff_const)

variable {n N : ℕ} {K : Set BasePoint} {c : ℝ} {p : Settings} {y : BasePoint}

namespace Chart
variable (b : Chart K n)

def gap (N : ℕ) (x : Point) := b.decay x - N*b.pi x

def transfer (N : ℕ) (q : State) : BasePoint × ℝ :=
  let x := (q.1,q.2.1)
  (b.pi x • Z x.2, b.gap N x * (q.2.2+ramp x) - ramp x - b.pi x*dz ramp x)

lemma gap_c (N : ℕ) : ContDiff ℝ (n+2:ℕ) (b.gap N) :=
  b.decay_c.sub (contDiff_const.mul (b.pi_c.of_le
    (by exact_mod_cast (show n+2 ≤ n+3 by omega))))

@[simp] lemma gap_zero (N : ℕ) (y : BasePoint) : b.gap N (0,y) = 1 := by simp [gap]

lemma transfer_c (N : ℕ) : ContDiff ℝ (n+2:ℕ) (b.transfer N) := by
  have hj : ContDiff ℝ (n+2:ℕ) (fun x : State => (x.1,x.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hr := (ramp_c (n+2)).comp hj
  have hz := (dz_c (n := n+2) (ramp_c _)).comp hj
  have hg := (b.gap_c N).comp hj
  have hp := (b.pi_c.of_le (show ((n+2:ℕ):ℕ∞ω) ≤ ↑(n+3:ℕ) by
    exact_mod_cast (show n+2 ≤ n+3 by omega))).comp hj
  exact (hp.smul (cmZ.comp contDiff_snd.fst)).prodMk
    (((hg.mul (contDiff_snd.snd.add hr)).sub hr).sub (hp.mul hz))

lemma transfer_zero (N : ℕ) (y : BasePoint) (v : ℝ) : b.transfer N (0,y,v) = (0,v) := by
  simp [transfer]

lemma eventual_gap (hK : IsCompact K) (N : ℕ) :
    ∀ᶠ c in 𝓝 (0:ℝ), ∀ y ∈ K, 0 < b.gap N (c,y) := by
  apply hK.eventually_forall_of_forall_eventually
  intro y _
  exact (b.gap_c N).continuous.continuousAt.eventually
    (lt_mem_nhds (show 0 < b.gap N (0,y) by simp))

end Chart

structure Weight (b : Chart K n) (N : ℕ) where
  B : Point → ℝ
  smooth : ContDiff ℝ (n+2:ℕ) B
  close : ∀ x, |B x-ramp x| ≤ 1/2
  law : ∀ᶠ c in 𝓝 (0:ℝ), ∀ y ∈ K,
    b.pi (c,y)*dz B (c,y) = b.gap N (c,y)*B (c,y)-ramp (c,y)

theorem weight (b : Chart K n) (hK : IsCompact K) (N : ℕ) : Nonempty (Weight b N) := by
  obtain ⟨u,hu⟩ := param_graph (W := b.transfer N) (n := n+1) (ε := 1/2) (still BasePoint)
    hK (by norm_num) (fun _ _ _ _ => (b.transfer_c N).contDiffAt) (fun y _ v _ =>
      b.transfer_zero N y v)
  let B := fun x => u x + ramp x
  refine ⟨⟨B,hu.smooth.add (ramp_c _),fun x => ?_,?_⟩⟩
  · simpa [B] using hu.bound x.1 x.2
  filter_upwards [hu.law] with c hc y hy
  have he := (hc y hy).1
  let x := (c,y)
  have hd : fderiv ℝ u x (b.pi x • ((0:ℝ),Z y)) =
      b.gap N x*B x-ramp x-b.pi x*dz ramp x := by
    rw [Prod.smul_mk,smul_zero]
    exact he
  rw [map_smul,smul_eq_mul] at hd
  have hs : dz B x = dz u x + dz ramp x := by
    exact ((Jet.of_has ((hu.smooth.differentiable (by simp)) x).hasFDerivAt (0,Z y)).add
      (Jet.of_has (((ramp_c 1).differentiable (by simp)) x).hasFDerivAt (0,Z y))).eq
  change b.pi x * dz u x = _ at hd
  change b.pi x * dz B x = _
  rw [hs,mul_add,hd,sub_add_cancel]

end CrossZero.Horizontal
