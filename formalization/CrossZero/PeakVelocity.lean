module

public import CrossZero.PeakPair

@[expose] public section

/-! In the increasing logarithmic height coordinate the upper label
has positive speed of loss, with the same power as its increment. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

namespace Shot
variable (f : Shot w c v a J)

def L (x : Family) := f.f.star x.1 + f.u.weight J x*f.f.A x
def U (x : Family) := (f.u.expo x.1*f.f.A x+x.2/J*lastD f.f.A x)/f.L x
def speed (x : Family) := f.u.weight J x*f.U x
def physical (x : Family) : Family := (x.1,f.e.height (turnY J x))
def top (x : Family) := Q c (f.physical x)
def entry (x : Family) : Foot := (x.1,f.L x)
def tail (x : Family) := w.tail c (fixedV v) (f.entry x)
def openAt (x : Family) := allowed b c x.1 (x.1.m*f.L x) 1

lemma L_c : ContDiffAt ℝ 8 f.L (ref a,0) :=
  ((f.f.star_c.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)).comp _ (f := @Prod.fst Settings ℝ)
    contDiffAt_fst).add ((Frame.weight_c f.order).1.mul f.f.smooth)

lemma L₀ : f.L (ref a,0) = pos (-a) := by
  rw [L,(Frame.weight_c f.order).2,zero_mul,add_zero,f.f.star0]

lemma Lp : 0 < f.L (ref a,0) := f.L₀.trans_gt (pos_pos _)

lemma U_c : ContDiffAt ℝ 7 f.U (ref a,0) := by
  have he := (f.u.expo_c.of_le (by norm_num : (7:ℕ∞ω) ≤ 15)).comp
    (ref a,0) (f := @Prod.fst Settings ℝ) contDiffAt_fst
  exact ((he.mul (f.f.smooth.of_le (by norm_num))).add
    ((contDiffAt_snd.div_const _).mul (lastD_smooth (n := 7) f.f.smooth))).div
      (f.L_c.of_le (by norm_num)) f.Lp.ne'

lemma Up : 0 < f.U (ref a,0) := by
  simp only [U,zero_div,zero_mul,add_zero,f.u.expo0]
  exact div_pos (mul_pos (add_pos one_pos (div_pos (pos_pos _) (pos_pos _))) f.f.positive) f.Lp

lemma entry₀ : f.entry (ref a,0) = (ref a,pos (-a)) := Prod.ext rfl f.L₀
lemma entry_c : ContDiffAt ℝ 8 f.entry (ref a,0) := contDiffAt_fst.prodMk f.L_c

lemma weight_pos (ht : 0 < x.2) : 0 < f.u.weight J x := by
  rw [Frame.weight,max_eq_left ht.le]
  exact rpow_pos_of_pos ht _

lemma motion (ht : 0 < x.2) (h : ContDiffAt ℝ 8 f.f.A x) (hp : 0 < f.L x) :
    HasDerivAt (fun t => f.L (x.1,t)) (f.L x*f.speed x*(J:ℝ)/x.2) x.2 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  have hw := Real.hasDerivAt_rpow_const (p := (J:ℝ)*f.u.expo x.1) (Or.inl ht.ne')
  have hs := (hw.mul (lastD_eq (n := 7) h)).const_add (f.f.star x.1)
  apply (hs.congr_deriv _).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds ht] with t ht'
    simp only [L,Frame.weight,max_eq_left (le_of_lt ht'),Pi.mul_apply]
  rw [Real.rpow_sub_one ht.ne',speed,U,Frame.weight,max_eq_left ht.le]
  field_simp

lemma tail_c (hn : 6 ≤ n) : ContDiffAt ℝ 8 f.tail (ref a,0) := by
  have hi := w.tail_c (Nat.succ_pos _) f.exit f.norm (pos_pos (-a)).le
    (V := fixedV v) contDiffAt_const
  rw [← f.entry₀] at hi
  exact (hi.of_le (by exact_mod_cast (show 8 ≤ n+2 by omega))).comp _ (f := f.entry) f.entry_c

lemma small (hn : 6 ≤ n) : ∃ R : Family → ℝ, ContDiffAt ℝ 7 R (ref a,0) ∧
    ∀ x : Family, f.tail x = x.1.m^(N+1) * R x := by
  have hi := w.remainder_c (Nat.succ_pos _) (Nat.succ_pos _) f.exit f.norm
    (pos_pos (-a)).le (V := fixedV v) contDiffAt_const
  rw [← f.entry₀] at hi
  refine ⟨fun x => f.L x^(N+1)*w.remainder c (fixedV v) (f.entry x),
    ((f.L_c.of_le (by norm_num)).pow _).mul
      ((hi.of_le (by exact_mod_cast (show 7 ≤ n+1 by omega))).comp _ (f := f.entry)
        (f.entry_c.of_le (by norm_num))),fun x => ?_⟩
  rw [tail,w.split,entry,mul_pow,mul_assoc];rfl

end Shot
end CrossZero.UpperArc.Peak
