module

public import CrossZero.PeakStraight

@[expose] public section

/-! Exact logarithmic rates on the straightened chart. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c : ℝ} {e : Cap c a}

namespace Wings
variable (u : Wings e)

def growth (z : Node) :=
  e.A (footY z)+e.C (footY z)*(z.2.2+u.g (footY z))-lastD u.g (footY z)
def fall (z : Node) :=
  lastD u.f (footY z)-(e.A (footY z)+e.C (footY z)*(z.2.2+u.f (footY z)))

lemma laws : ∀ᶠ z in 𝓝 (tip a),
    e.acc z.1 z.2.1 z.2.2 - lastD u.g (footY z)*z.2.2 = u.growth z*(u.rect z).2.1 ∧
    lastD u.f (footY z)*z.2.2 - e.acc z.1 z.2.1 z.2.2 = -u.fall z*(u.rect z).2.2 := by
  have ht : Tendsto footY (𝓝 (tip a)) (𝓝 (ref a,0)) := (footY_c (n := 1)).continuous.continuousAt
  filter_upwards [ht.eventually u.right.invariant,ht.eventually u.left.invariant] with z hf hg
  simp only [Cap.acc,growth,fall,rect,footY] at *
  constructor
  · linear_combination -hg
  · linear_combination hf

lemma rates_c : ContDiffAt ℝ 15 u.growth (tip a) ∧ ContDiffAt ℝ 15 u.fall (tip a) := by
  have h₁ := (lastD_smooth (n := 15) u.right.smooth).comp (tip a) (f := footY) footY_c.contDiffAt
  have h₂ := (lastD_smooth (n := 15) u.left.smooth).comp (tip a) (f := footY) footY_c.contDiffAt
  have h₃ := (u.right.smooth.of_le (by norm_num : (15:ℕ∞ω) ≤ 16)).comp
    (tip a) (f := footY) footY_c.contDiffAt
  have h₄ := (u.left.smooth.of_le (by norm_num : (15:ℕ∞ω) ≤ 16)).comp
    (tip a) (f := footY) footY_c.contDiffAt
  have h₅ := (e.smooth_all.2.1.of_le (by norm_num : (15:ℕ∞ω) ≤ 16)).comp
    (tip a) (f := footY) footY_c.contDiffAt
  have h₆ := (e.smooth_all.2.2.of_le (by norm_num : (15:ℕ∞ω) ≤ 16)).comp
    (tip a) (f := footY) footY_c.contDiffAt
  exact ⟨(h₅.add (h₆.mul (contDiffAt_snd.snd.add h₄))).sub h₂,
    h₁.sub (h₅.add (h₆.mul (contDiffAt_snd.snd.add h₃)))⟩

lemma growth0 : u.growth (tip a) = pos a := by
  simp only [growth,footY,tip,e.A_ref,e.C_ref,u.left.slope,zero_mul,add_zero]
  linarith [gap_eq a]

lemma fall0 : u.fall (tip a) = pos (-a) := by
  simp only [fall,footY,tip,e.A_ref,e.C_ref,u.right.slope,zero_mul,add_zero]
  linarith [gap_eq a]

end Wings

namespace Frame
variable (u : Frame e)

def rate (z : Node) := u.fall (u.back z)/u.growth (u.back z)
def clock (z : Node) := u.growth (u.back z)

lemma rate0 : u.rate (tip a) = pos (-a)/pos a := by rw [rate,u.back_tip,u.growth0,u.fall0]

lemma clock0 : u.clock (tip a) = pos a := by rw [clock,u.back_tip,u.growth0]

lemma clock_c : ContDiffAt ℝ 15 u.clock (tip a) := by
  have hg := u.rates_c.1
  rw [← u.back_tip] at hg
  exact hg.comp _ (f := u.back) (u.back_c.of_le (by norm_num))

lemma rate_c : ContDiffAt ℝ 15 u.rate (tip a) := by
  have hf := u.rates_c.2
  rw [← u.back_tip] at hf
  exact (hf.comp _ (f := u.back) (u.back_c.of_le (by norm_num))).div u.clock_c
    (u.clock0.trans_gt (pos_pos a)).ne'

lemma eigen : ∀ᶠ p in 𝓝 (ref a),
    u.rate (p,0,0) = -lastD u.g (p,0)/lastD u.f (p,0) := by
  have ht : Tendsto (fun p : Settings => (p,(0:ℝ),(0:ℝ))) (𝓝 (ref a)) (𝓝 (tip a)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [u.spectrum,ht.eventually u.backward] with p he hb
  have hr : u.rect (p,0,0) = (p,0,0) := by simp [Wings.rect,footY,u.right.zero,u.left.zero]
  rw [hr] at hb
  rw [rate,hb]
  simp only [Wings.growth,Wings.fall,footY,u.right.zero,u.left.zero,add_zero,mul_zero,← he.2.2.1]
  congr 1 <;> ring

end Frame
end CrossZero.UpperArc.Peak
