module

public import CrossZero.CornerGates

@[expose] public section

/-! Smooth reduced rates. The vanished factors are kept separate
when differentiating their logarithms on the open branch. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}

namespace Pair
variable (h : Pair W c v)
open Real

def m := h.e.M h.r.g
def V (x : Family) := h.e.j h.r.g x*(1+x.2*lastD h.f.U x/h.f.U x)
def U (x : Family) := lastD h.g.R x/h.g.R x
def lrate (x : Family) := (x.2-h.e.τ x.1)*h.V x
def rrate (x : Family) := h.d.E x*h.U (h.launch x)
def dl (x : Family) := x.2*h.e.j h.r.g x + h.m x*lastD h.V x/h.V x
def dr (x : Family) := 1+h.d.E x*lastD h.U (h.launch x)/h.U (h.launch x)
def E (x : Family) := h.dr x - h.dl x

@[simp] lemma V0 : h.V tip = 1 := by rw [V,h.e.j_ref];simp [tip]
lemma U0 : 0 < h.U tip := by rw [U,h.g.value,div_one]; exact h.g.positive
@[simp] lemma dl0 : h.dl tip = 0 := by rw [dl,m,h.e.M_ref];simp [tip]
@[simp] lemma dr0 : h.dr tip = 1 := by rw [dr,h.d.E0];simp
@[simp] lemma E0 : h.E tip = 1 := by rw [E,h.dr0,h.dl0,_root_.sub_zero]

lemma m_c : ContDiffAt ℝ 18 h.m tip := h.e.M_c h.r.g
lemma V_c : ContDiffAt ℝ 9 h.V tip := ((h.e.j_c _).of_le (by norm_num)).mul
    (contDiffAt_const.add ((contDiffAt_snd.mul (lastD_smooth (n := 9) h.f.smooth)).div
      (h.f.smooth.of_le (by norm_num)) h.f.positive.ne'))
lemma U_c : ContDiffAt ℝ 9 h.U tip :=
  (lastD_smooth (n := 9) h.g.smooth).div (h.g.smooth.of_le (by norm_num))
    (by rw [h.g.value];exact one_ne_zero)
lemma eval_c {F : Family → ℝ} {n : ℕ∞ω} (hn : n ≤ 16)
    (hf : ContDiffAt ℝ n F tip) : ContDiffAt ℝ n (fun x => F (h.launch x)) tip := by
  rw [← h.launch0] at hf
  exact hf.comp _ (f := h.launch) ((h.launch_c.of_le hn).contDiffAt)
lemma lrate_c : ContDiffAt ℝ 9 h.lrate tip :=
  (contDiffAt_snd.sub ((h.e.smooth.of_le (by norm_num)).comp tip
    (f := Prod.fst) contDiffAt_fst)).mul h.V_c
lemma rrate_c : ContDiffAt ℝ 9 h.rrate tip :=
  (h.d.smooth.of_le (by norm_num)).contDiffAt.mul (h.eval_c (by norm_num) h.U_c)
lemma dl_c : ContDiffAt ℝ 8 h.dl tip :=
  (contDiffAt_snd.mul ((h.e.j_c _).of_le (by norm_num))).add
    (((h.m_c.of_le (by norm_num)).mul (lastD_smooth (n := 8) h.V_c)).div
      (h.V_c.of_le (by norm_num)) (by rw [h.V0];exact one_ne_zero))
lemma dr_c : ContDiffAt ℝ 8 h.dr tip :=
  contDiffAt_const.add (((h.d.smooth.of_le (by norm_num)).contDiffAt.mul
    (h.eval_c (by norm_num) (lastD_smooth (n := 8) h.U_c))).div
      (h.eval_c (by norm_num) (h.U_c.of_le (by norm_num))) (by rw [h.launch0];exact h.U0.ne'))
lemma E_c : ContDiffAt ℝ 8 h.E tip := h.dr_c.sub h.dl_c

lemma m_pos : ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 → 0 < h.m x := by
  filter_upwards [h.e.positive h.r.g] with x hx hi
  obtain ⟨hs,ht⟩ := max_lt_iff.mp hi
  exact mul_pos (mul_pos hs (sub_pos.mpr ht)) hx.2.2.1

lemma atten : ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 → 0 < h.d.E x ∧
    HasDerivAt (fun t => h.d.E (x.1,t)) (h.d.E x/h.m x) x.2 := by
  filter_upwards [h.m_pos,h.d.law,h.d.positive] with x hx he hp hw
  exact ⟨hp hw,(lastD_eq (n := 15) h.d.smooth.contDiffAt (x := x)).congr_deriv
    ((eq_div_iff (hx hw).ne').mpr ((mul_comm ..).trans he))⟩

end Pair
end CrossZero.UpperArc.Corner
