module

public import CrossZero.UpperPair

@[expose] public section

/-! A regular outgoing arc on any limiting straight invariant line.
The positive foot l is a root of l²+a l+k. This treats the upper saddle
and the straight outgoing branches at infinity in common coordinates. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {z : Plane} {c a k l y t T M : ℝ} {b : Chart K n}

def line (k l y : ℝ) : Plane := (-base k y/l,y)
def off (k l : ℝ) (z : Plane) := z.1+base k z.2/l

structure Ray (a k l : ℝ) : Prop where
  pos : 0 < l
  root : cubic a k l = 0

@[simp] lemma off_zero (k l y : ℝ) : off k l (line k l y) = 0 := by simp [off,line,neg_div]

lemma off_recover (k l : ℝ) (z : Plane) :
    z = line k l z.2 + (off k l z,0) := by
  ext <;> simp [line,off,neg_div]

@[fun_prop] lemma line_c {j : ℕ∞ω} (k l : ℝ) : ContDiff ℝ j (line k l) := by
  unfold line base;fun_prop

lemma line_deriv (k l y : ℝ) : HasDerivAt (line k l) (-k/l,1) y := by
  apply (((((hasDerivAt_id' y).const_mul k).const_add 1).neg.div_const l).prodMk
    (hasDerivAt_id' y)).congr_deriv
  simp

lemma line_left (hl : 0 < l) (hy : 0 < base k y) : (line k l y).1 < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos hy) hl

lemma Ray.tangent (h : Ray a k l) (y : ℝ) :
    linear a k (line k l y) = (-base k y/l) • ((-k/l,1) : Plane) := by
  have hl := h.pos
  have he := h.root
  unfold cubic at he
  simp only [linear,line,Prod.smul_mk,smul_eq_mul,mul_one,Prod.mk.injEq,and_true,base]
  field_simp
  linear_combination -(1+k*y)*he

lemma Ray.off_linear (h : Ray a k l) (z : Plane) :
    (linear a k z).1+k*(linear a k z).2/l = -l*off k l z := by
  have he := h.root
  unfold cubic at he
  have hl := h.pos
  unfold linear off base
  field_simp
  linear_combination z.1*he

namespace Section

set_option maxHeartbeats 800000 in
lemma at_line_end (b : Chart (outer M) n) (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M)
    (hl : 0 < l) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), near b c (atLimit a k) (line k l 0) := by
  let p := atLimit a k
  let z := line k l 0
  have hz : z.1 < 0 := by simp [z,line,base];exact div_neg_of_neg_of_pos (by norm_num) hl
  have hc' := (encode_c (r := 1) 0 p hz).continuousAt.comp
    (x := ((0:ℝ),p,z)) (f := Prod.snd) continuousAt_snd
  have hc : ContinuousAt (fun x : ℝ × Settings × Plane => encode x.1 x.2.1 x.2.2) (0,p,z) :=
    continuousAt_fst.prodMk hc'.snd
  have hi := hc.tendsto
  have hv : verticalScale z = 0 := by simp [z,verticalScale,z,line]
  change Tendsto _ _ (𝓝 ((0:ℝ),atFoot (p,ratio z),verticalScale z)) at hi
  rw [hv] at hi
  have he := hi.eventually (b.valid_at (inside hM hp hz))
  have ht : Tendsto (fun c : ℝ => (c,p,z)) (𝓝[>] 0) (𝓝 (0,p,z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr he)] with c hc'
  exact (show ContinuousAt (fun x : Settings × Plane => (c,x)) (p,z) by fun_prop).eventually hc'

end Section
end CrossZero.UpperArc
