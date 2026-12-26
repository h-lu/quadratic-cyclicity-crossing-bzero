module

public import CrossZero.AfterPatch
public import CrossZero.EquatorAxis

@[expose] public section

/-! In an outgoing patch the angular motion must cross its
minimum. On the centre this forces a negative discriminant for
the physical horizontal polynomial at both feet. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}
open Center

lemma discriminant (ha : 0 < a) (hκ : 0 < κ) :
    ∀ᶠ p in 𝓝 baseP, Allowed c κ p (1+a) → tilt c p ^ 2 < 4*p.k := by
  have ht : Tendsto (fun p => -tilt c p/2) (𝓝 baseP) (𝓝 1) := by
    have hc : ContinuousAt (fun p => -tilt c p/2) baseP :=
      (((continuousAt_fst.snd.div (J_c c (-2) 1).continuousAt (by simp)).neg).div_const _)
    simpa [baseP] using hc.tendsto
  filter_upwards [ht.eventually (Icc_mem_nhds (by unfold low;linarith : low κ < 1)
    (by linarith : 1 < 1+a)),ht.eventually (lt_mem_nhds zero_lt_one)] with p hh hp hd
  have hq := pos_of_mul_pos_right (hd _ hh) (sq_nonneg (J c p))
  have hq' := mul_pos hp hq
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hq'
  linarith

lemma identity {k : ℝ} (hk : 0 < 1+4*k) :
    q₀ k^2 * ((1-Bstar k)*Mixed.gain k) = 1 := by
  have hh : q₀ k*Mixed.gain k = 1+2*(k*q₀ k) := mul_div_cancel₀ _ (q₀_pos _).ne'
  rw [sub_mul,one_mul,Mixed.star_mul hk]
  linear_combination q₀ k*hh + q₀_identity hk.le

lemma axis_gap {y : Slice} (hy : Center.OK c y.1) (hm : 0 < y.1.1.1)
    (hj : (J c (Center.axis c y).1.flip)^2 = 1-Peak.B c (Center.axis c y).1.flip)
    (hd : tilt c (Center.axis c y).1.flip ^ 2 < 4*(Center.axis c y).1.flip.k) :
    (Center.axis c y).1.b^2 < 4*(Center.axis c y).1.g := by
  let k := Center.coeff c y.1
  let j := J c (Center.axis c y).1.flip
  have hj' : j^2 = 1-Bstar k := by
    rw [show j^2 = _ from hj,Peak.B,Settings.flip_g]
    change 1-c^2*(0+star c y.1) = _
    rw [zero_add,star_eq hy]
  have hh : (y.2/j)^2 < 4*y.1.1.2 := by
    change (-y.2/j)^2 < 4*y.1.1.2 at hd
    rw [neg_div,neg_sq] at hd
    exact hd
  have hs : j^2 * (q₀ k)^2 = 1/Mixed.gain k := by
    rw [hj',eq_div_iff hy.2.ne']
    linear_combination identity hy.1
  have hj0 : j ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),zero_mul] at hs
    exact (one_div_pos.mpr hy.2).ne hs
  have hq := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_ne_zero hj0)).mp
    (by rw [← div_pow];exact hh : y.2^2/j^2 < 4*y.1.1.2)) (pow_pos (q₀_pos k) 2)
  rw [mul_assoc (4*y.1.1.2),hs] at hq
  change (0-y.1.1.1*y.2*q₀ k)^2 < 4*(0+(y.1.1.1^2*y.1.1.2/Mixed.gain k))
  rw [zero_sub,neg_sq,zero_add]
  convert mul_lt_mul_of_pos_left hq (pow_pos hm 2) using 1 <;> ring

end CrossZero.UpperArc.Double.After
