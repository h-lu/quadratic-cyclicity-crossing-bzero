module

public import CrossZero.SaddleForm

@[expose] public section

/-! A single regular equation describes the whole transit. The ratio of
entry and exit scales is an independent parameter at the limiting corner. -/
noncomputable section
open Filter Set Topology Real
open scoped ContDiff unitInterval
namespace CrossZero.Saddle

abbrev Input := Params × ℝ × ℝ × ℝ
abbrev Step := Input × ℝ × ℝ
def start (d : ℝ) : Input := (ref d,0,0,0)

namespace Input
abbrev t (x : Input) := x.2.1
abbrev W (x : Input) := x.2.2.1
abbrev j (x : Input) := x.2.2.2
def r (x : Input) (s : ℝ) := 1+(x.j-1)*s

lemma r_zero (x : Input) : x.r 0 = 1 := by simp [r]
lemma r_one (x : Input) : x.r 1 = x.j := by unfold r; ring
lemma r_mem {x : Input} {s : ℝ} (hj : x.j ≤ 1) (hs : s ∈ I) :
    x.r s ∈ Icc x.j 1 := by
  unfold r; constructor <;> nlinarith [hs.1,hs.2]
lemma r_der (x : Input) (s : ℝ) : HasDerivAt x.r (x.j-1) s := by
  exact (((hasDerivAt_id' s).const_mul (x.j-1)).const_add 1).congr_deriv (mul_one _)

end Input

namespace Form

variable {d : ℝ} (c : Form d)

def power (k : ℝ) (x : Step) := (max (x.1.r x.2.1) 0)^(c.expo x.1.1-k)
def Z (x : Step) := x.1.W * exp x.2.2 * c.power 0 x

def rhs (x : Step) :=
  (x.1.j-1) * (x.1.W * exp x.2.2) * c.power 10 x *
    homogenize 9 c.R ((x.1.1,c.Z x),x.1.r x.2.1,x.1.t)

lemma power_smooth {s k : ℝ} (hk : k ≤ 10) :
    ContDiffAt ℝ 4 (c.power k) (start d,s,0) := by
  have h1 : ContDiffAt ℝ 4 (fun x : Step => x.1.r x.2.1) (start d,s,0) := by
    unfold Input.r Input.j; fun_prop
  have h2 : ContDiffAt ℝ 4 (fun x : Step => c.expo x.1.1) (start d,s,0) :=
    ContDiffAt.comp (g := c.expo) (f := fun x : Step => x.1.1) (start d,s,0)
      (c.expoC.of_le (by norm_num : (4:ℕ∞ω) ≤ 11)) (by fun_prop)
  let z : Step → ℝ × ℝ := fun x => (x.1.r x.2.1,c.expo x.1.1-k)
  have hz : ContDiffAt ℝ 4 z (start d,s,0) := h1.prodMk (h2.sub contDiffAt_const)
  have h3 : ((4:ℕ):ℝ) < (z (start d,s,0)).2 := by
    change ((4:ℕ):ℝ) < c.expo (ref d) - k
    norm_num; linarith [c.expo_large]
  exact (high_power 4 h3).comp (start d,s,0) (f := z) hz

lemma Z_smooth (s : ℝ) : ContDiffAt ℝ 4 c.Z (start d,s,0) := by
  exact (show ContDiffAt ℝ 4 (fun x : Step => x.1.W * exp x.2.2) (start d,s,0)
    by unfold Input.W; fun_prop).mul (c.power_smooth (by norm_num))

lemma rhs_smooth (s : ℝ) : ContDiffAt ℝ 4 c.rhs (start d,s,0) := by
  have h := homogeneous_smooth (n := 4) (k := 9) (by decide) c.Rs c.Rc
  have h1 := c.Z_smooth s
  have h2 := c.power_smooth (s := s) (k := 10) le_rfl
  have h3 : ContDiffAt ℝ 4 (fun x : Step => ((x.1.1,c.Z x),x.1.r x.2.1,x.1.t))
      (start d,s,0) := by
    unfold Input.r Input.j Input.t; fun_prop
  refine ContDiffAt.mul ?_ (h.contDiffAt.comp _ h3)
  unfold Input.j Input.W; fun_prop

lemma rhs_zero (s v : ℝ) : c.rhs (start d,s,v) = 0 := by
  simp [rhs,Input.W,start]

lemma Z_eq {x : Step} (hr : 0 < x.1.r x.2.1) :
    c.Z x = x.1.W * exp x.2.2 * (x.1.r x.2.1)^(c.expo x.1.1) := by
  simp [Z,power,max_eq_left hr.le]

lemma rhs_eq {x : Step} (hr : 0 < x.1.r x.2.1) :
    c.rhs x = (x.1.j-1) / (x.1.r x.2.1) * c.Z x *
      c.R ((x.1.1,c.Z x),x.1.t / x.1.r x.2.1) := by
  let r := x.1.r x.2.1
  have hp : r^(c.expo x.1.1-10) * r^9 = r^(c.expo x.1.1) / r := by
    rw [← Real.rpow_natCast r 9,← Real.rpow_add hr,
      show c.expo x.1.1-10+((9:ℕ):ℝ) = c.expo x.1.1-1 by norm_num; ring,
      Real.rpow_sub_one hr.ne']
  unfold rhs
  simp only [homogenize,proj,smul_eq_mul,power,max_eq_left hr.le]
  rw [c.Z_eq hr]
  change _ * r^(c.expo x.1.1-10) * (r^9 * _) = _
  rw [← mul_assoc, mul_assoc _ (r^(c.expo x.1.1-10)) (r^9), hp]
  ring

end Form

structure Transit (d : ℝ) extends Form d where
  S : Input → C(I,ℝ)
  S0 : S (start d) = 0
  Sc : ContDiffAt ℝ 4 S (start d)
  ode : ∀ᶠ x in 𝓝 (start d), ∃ y : ℝ → ℝ, y 0 = 0 ∧ (∀ t : I, y t = S x t) ∧
        ∀ t ∈ I, HasDerivAt y (toForm.rhs (x,t,y t)) t

theorem transit {d : ℝ} (h : Power.Negative.small d) : Nonempty (Transit d) := by
  obtain ⟨c⟩ := curves h
  obtain ⟨a⟩ := chart c
  obtain ⟨b⟩ := form a
  obtain ⟨S,hc,h0,he⟩ := profile_ode (n := 4) (p := start d) (f := b.rhs)
    (by decide) (fun s _ => b.rhs_smooth s) (fun s _ => b.rhs_zero s)
  exact ⟨⟨b,S,h0,hc,he⟩⟩

end CrossZero.Saddle
