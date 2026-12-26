module

public import CrossZero.CornerRoot
public import CrossZero.DoubleAttenuation

@[expose] public section

/-! A smooth integrating factor on the full parameter space.
The auxiliary source is identically zero in the central box. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

namespace Graph
variable (g : Graph c)

def zone := Icc (-1:ℝ) 3
def source (y : ℝ) := Real.smoothTransition (y-2)
lemma source_c (n : ℕ) : ContDiff ℝ n source :=
  ((Real.smoothTransition.contDiff (n := (⊤:ℕ∞))).of_le (by simp)).comp
    (f := fun y : ℝ => y-2) (by fun_prop)

def drive (x : Line) := x.2*g.curve (arg x.1 x.2)
def forcing (z : Lift) : Plane :=
  let x := arg z.1 z.2.1
  let v := g.drive (z.1,z.2.1)
  (v,g.decay x*z.2.2-v*deriv source z.2.1)

lemma forcing_c : ContDiff ℝ 16 g.forcing := by
  let r (z : Lift) := arg z.1 z.2.1
  have hr : ContDiff ℝ 16 r := by unfold r arg;fun_prop
  have hh := contDiff_snd.fst.mul ((g.curve_c.of_le (show 16 ≤ (19:ℕ∞ω) by norm_num)).comp hr)
  have hd : ContDiff ℝ 16 (deriv source) := ContDiff.deriv' ((source_c 17).of_le (by norm_num))
  exact hh.prodMk ((((g.decay_c.of_le (by norm_num)).comp hr).mul contDiff_snd.snd).sub
    (hh.mul (hd.comp contDiff_snd.fst)))

structure Kernel (g : Graph c) where
  B : Line → ℝ
  smooth : ContDiff ℝ 16 B
  close : ∀ p y, |B (p,y)-source y| ≤ 1/2
  law : ∀ᶠ p in 𝓝 (0:Par), ∀ y ∈ zone, ∃ d,
    HasDerivAt (fun t => B (p,t)) d y ∧
    g.drive (p,y)*d = g.decay (arg p y)*(B (p,y)-source y)

theorem kernel : Nonempty (Kernel g) := by
  obtain ⟨f,hf⟩ := param_graph (W := g.forcing) (n := 15) (ε := 1/2) (still ℝ)
    (show IsCompact zone from isCompact_Icc) (by norm_num)
    (fun _ _ _ _ => g.forcing_c.contDiffAt) (fun y _ v _ => by
      simp [forcing,drive,show arg 0 y = tip by simp [arg,tip],still])
  let B (x : Line) := f x + source x.2
  refine ⟨⟨B,hf.smooth.add ((source_c 16).comp contDiff_snd),fun q y => ?_,?_⟩⟩
  · simpa [B] using hf.bound q y
  filter_upwards [hf.law] with q hq y hy
  have he := (hq _ hy).1
  let d := fderiv ℝ f (q,y) (0,1)
  have hh : g.drive (q,y)*d = g.decay (arg q y)*f (q,y)-g.drive (q,y)*deriv source y := by
    change g.drive (q,y) • (fderiv ℝ f (q,y) (0,1)) = _
    rw [← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
    exact he
  have hd : HasDerivAt (fun t => f (q,t)) d y :=
    (Jet.of_has ((hf.smooth.differentiable (by norm_num)) _).hasFDerivAt _).along
      ((hasDerivAt_const y q).prodMk (hasDerivAt_id' y))
  exact ⟨_,hd.add (((source_c 1).differentiable (by norm_num)) y).hasDerivAt,by
    dsimp [B];linarith⟩

end Graph
end CrossZero.UpperArc.Corner
