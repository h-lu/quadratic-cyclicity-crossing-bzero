module

public import CrossZero.RamifiedForm

@[expose] public section

/-! A single regular equation describes the whole transit. The ratio of
entry and exit scales is an independent parameter at the limiting corner. -/
noncomputable section
open Filter Set Topology Real
open scoped ContDiff unitInterval
namespace CrossZero.Ramified
open Saddle
variable {P : Type}

abbrev Input (P : Type) := P × ℝ × ℝ × ℝ
abbrev Step (P : Type) := Input P × ℝ × ℝ
def start (p : P) : Input P := (p,0,0,0)

namespace Input
abbrev t (x : Input P) := x.2.1
abbrev W (x : Input P) := x.2.2.1
abbrev j (x : Input P) := x.2.2.2
def r (x : Input P) (s : ℝ) := 1+(x.j-1)*s

lemma r_zero (x : Input P) : x.r 0 = 1 := by simp [r]
lemma r_one (x : Input P) : x.r 1 = x.j := by unfold r; ring
lemma r_mem {x : Input P} {s : ℝ} (hj : x.j ≤ 1) (hs : s ∈ I) :
    x.r s ∈ Icc x.j 1 := by
  unfold r; constructor <;> nlinarith [hs.1,hs.2]
lemma r_der (x : Input P) (s : ℝ) : HasDerivAt x.r (x.j-1) s := by
  exact (((hasDerivAt_id' s).const_mul (x.j-1)).const_add 1).congr_deriv (mul_one _)

end Input

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
namespace Form

variable (c : Form p)

def power (k : ℝ) (x : Step P) := (max (x.1.r x.2.1) 0)^(c.expo x.1.1-k)
def Z (x : Step P) := x.1.W * exp x.2.2 * c.power 0 x

def rhs (x : Step P) :=
  (x.1.j-1) * (x.1.W * exp x.2.2) * c.power 18 x *
    homogenize 17 c.R ((x.1.1,c.Z x),x.1.r x.2.1,x.1.t)

lemma power_smooth {s k : ℝ} (hk : k ≤ 18) :
    ContDiffAt ℝ 8 (c.power k) (start p,s,0) := by
  have h1 : ContDiffAt ℝ 8 (fun x : Step P => x.1.r x.2.1) (start p,s,0) := by
    unfold Input.r Input.j; fun_prop
  have h2 : ContDiffAt ℝ 8 (fun x : Step P => c.expo x.1.1) (start p,s,0) :=
    ContDiffAt.comp (g := c.expo) (f := fun x : Step P => x.1.1) (start p,s,0)
      (c.expoC.of_le (by norm_num : (8:ℕ∞ω) ≤ 11)) (by fun_prop)
  let z : Step P → ℝ × ℝ := fun x => (x.1.r x.2.1,c.expo x.1.1-k)
  have hz : ContDiffAt ℝ 8 z (start p,s,0) := h1.prodMk (h2.sub contDiffAt_const)
  have h3 : ((8:ℕ):ℝ) < (z (start p,s,0)).2 := by
    change ((8:ℕ):ℝ) < c.expo (p) - k
    norm_num; change 8 < c.rate (origin p)-k; linarith [c.large]
  exact (high_power 8 h3).comp (start p,s,0) (f := z) hz

lemma Z_smooth (s : ℝ) : ContDiffAt ℝ 8 c.Z (start p,s,0) := by
  exact (show ContDiffAt ℝ 8 (fun x : Step P => x.1.W * exp x.2.2) (start p,s,0)
    by unfold Input.W; fun_prop).mul (c.power_smooth (by norm_num))

lemma rhs_smooth (s : ℝ) : ContDiffAt ℝ 8 c.rhs (start p,s,0) := by
  have h := homogeneous_smooth (n := 8) (k := 17) (by decide) c.Rs c.Rc
  have h1 := c.Z_smooth s
  have h2 := c.power_smooth (s := s) (k := 18) le_rfl
  have h3 : ContDiffAt ℝ 8 (fun x : Step P => ((x.1.1,c.Z x),x.1.r x.2.1,x.1.t))
      (start p,s,0) := by
    unfold Input.r Input.j Input.t; fun_prop
  refine ContDiffAt.mul ?_ (h.contDiffAt.comp _ h3)
  unfold Input.j Input.W; fun_prop

lemma rhs_zero (s v : ℝ) : c.rhs (start p,s,v) = 0 := by
  simp [rhs,Input.W,start]

lemma Z_eq {x : Step P} (hr : 0 < x.1.r x.2.1) :
    c.Z x = x.1.W * exp x.2.2 * (x.1.r x.2.1)^(c.expo x.1.1) := by
  simp [Z,power,max_eq_left hr.le]

lemma rhs_eq {x : Step P} (hr : 0 < x.1.r x.2.1) :
    c.rhs x = (x.1.j-1) / (x.1.r x.2.1) * c.Z x *
      c.R ((x.1.1,c.Z x),x.1.t / x.1.r x.2.1) := by
  let r := x.1.r x.2.1
  have hp : r^(c.expo x.1.1-18) * r^17 = r^(c.expo x.1.1) / r := by
    rw [← Real.rpow_natCast r 17,← Real.rpow_add hr,
      show c.expo x.1.1-18+((17:ℕ):ℝ) = c.expo x.1.1-1 by norm_num; ring,
      Real.rpow_sub_one hr.ne']
  unfold rhs
  simp only [homogenize,proj,smul_eq_mul,power,max_eq_left hr.le]
  rw [c.Z_eq hr]
  change _ * r^(c.expo x.1.1-18) * (r^17 * _) = _
  rw [← mul_assoc, mul_assoc _ (r^(c.expo x.1.1-18)) (r^17), hp]
  ring

end Form

structure Transit (p : P) extends Form p where
  S : Input P → C(I,ℝ)
  S0 : S (start p) = 0
  Sc : ContDiffAt ℝ 8 S (start p)
  ode : ∀ᶠ x in 𝓝 (start p), ∃ y : ℝ → ℝ, y 0 = 0 ∧ (∀ t : I, y t = S x t) ∧
        ∀ t ∈ I, HasDerivAt y (toForm.rhs (x,t,y t)) t

theorem transit [CompleteSpace P] (b : Form p) : ∃ c : Transit p, c.toForm = b := by
  obtain ⟨S,hc,h0,he⟩ := profile_ode (n := 8) (p := start p) (f := b.rhs)
    (by decide) (fun s _ => b.rhs_smooth s) (fun s _ => b.rhs_zero s)
  exact ⟨⟨b,S,h0,hc,he⟩,rfl⟩

end CrossZero.Ramified
