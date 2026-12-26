module

public import CrossZero.PathLogs

@[expose] public section

/-! Varying g in the original family, with drift and distance from
the moving saddle fixed. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}

def slice (x : Full) (g : ℝ) : Full := ((x.1.1,g),x.2)
def Dg (f : Full → ℝ) (x : Full) := deriv (fun g => f (slice x g)) x.1.2

lemma slice_c (x : Full) : Continuous (slice x) := by unfold slice;fun_prop
lemma slice_t (x : Full) : Tendsto (slice x) (𝓝 x.1.2) (𝓝 x) := (slice_c x).tendsto _

lemma Dg_c {f : Full → ℝ} {n : ℕ} (hf : ContDiffAt ℝ (n+1:ℕ) f x) :
    ContDiffAt ℝ n (Dg f) x := by
  let perm (y : Full) : Full := ((y.1.1,y.2),y.1.2)
  have hp : ∀ n : ℕ, ContDiff ℝ n perm := by intro n;unfold perm;fun_prop
  have hh : ContDiffAt ℝ (n+1:ℕ) f (perm (perm x)) := hf
  exact (lastD_smooth (n := n) (hh.comp _ (f := perm) (hp _).contDiffAt)).comp _
    (f := perm) (hp _).contDiffAt

lemma Dg_eq {f : Full → ℝ} {n : ℕ} (hf : ContDiffAt ℝ (n+1:ℕ) f x) :
    HasDerivAt (fun g => f (slice x g)) (Dg f x) x.1.2 := by
  have hc : ContDiffAt ℝ (n+1:ℕ) f (slice x x.1.2) := hf
  exact ((hc.comp _ (f := slice x) (by unfold slice;fun_prop)).differentiableAt
    (by simp)).hasDerivAt

lemma estimate {L R d A B U V l r' : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hU : 0 < U) (hA : ε*|A| + B/2 < 0) (hV : d*|V| < -B/2*U)
    (hε : L < ε*R) (hd : 0 < d) (hδ : 0 ≤ δ) (hz : L-R+δ*U ≤ 0)
    (hl : d*l = -A*L) (hr : d*r' = -B*R) : l-r'+δ*V < 0 := by
  have ha : d*l < -B/2*R := by
    calc
      _ = -A*L := hl
      _ ≤ |A| * L := mul_le_mul_of_nonneg_right (neg_le_abs _) hL.le
      _ ≤ |A| * (ε*R) := mul_le_mul_of_nonneg_left hε.le (abs_nonneg _)
      _ < -B/2*R := by linarith [mul_lt_mul_of_pos_right hA hR]
  have hv : d*V < -B/2*U :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hd.le).trans_lt hV
  have hB : 0 < -B/2 := pos_of_mul_pos_left (lt_of_le_of_lt
    (mul_nonneg hd.le (abs_nonneg V)) hV) hU.le
  have h : δ*U < R := by linarith
  apply neg_of_mul_neg_right _ hd.le
  linarith [mul_lt_mul_of_pos_left h hB,mul_le_mul_of_nonneg_left hv.le hδ]

namespace Setup
variable (P : Setup)

lemma expansion (u : P.Coefficient) : ∀ᶠ x in 𝓝 (0:Full),
    Dg P.F x = lastD P.TL x.1-lastD P.TR x.1 + x.2*Dg u.U x := by
  filter_upwards [eventually_eventually_nhds.mpr u.identity,
    continuousAt_fst.eventually (P.TL_smooth.eventually (by simp)),
    continuousAt_fst.eventually (P.TR_smooth.eventually (by simp)),
    u.smooth.eventually (by simp)] with x he hl hr hu
  have hd := ((lastD_eq (n := 7) hl).sub (lastD_eq (n := 7) hr)).add
    ((Dg_eq (n := 5) hu).const_mul x.2)
  exact (hd.congr_of_eventuallyEq (f₁ := fun g => P.F (slice x g))
    ((slice_t x).eventually he)).deriv

lemma less : ∀ᶠ x in 𝓝 (0:Full), 0 < x.1.1.1 → 0 ≤ x.2 →
    P.F x ≤ 0 → Dg P.F x < 0 := by
  obtain ⟨u⟩ := P.coefficient
  have ha := (lastD_smooth (n := 7) P.AL_smooth).continuousAt
  have hb := (lastD_smooth (n := 7) P.AR_smooth).continuousAt
  have hc : ContinuousAt (fun ε : ℝ => ε*|lastD P.AL 0|+lastD P.AR 0/2) 0 := by fun_prop
  obtain ⟨ε,hε,h⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    (hc.continuousWithinAt.eventually (gt_mem_nhds
      (by linarith [P.AR_deriv] : 0*|lastD P.AL 0|+lastD P.AR 0/2 < 0)))).exists
  have hv := (P.d_smooth.continuous.continuousAt.comp (f := @Prod.fst Arg ℝ)
    (x := (0:Full)) continuousAt_fst).mul (Dg_c (n := 5) u.smooth).continuousAt.abs
  have hw := ((hb.comp (f := @Prod.fst Arg ℝ) continuousAt_fst).neg.div_const 2).mul
    u.smooth.continuousAt
  have h₁ : P.d 0*|Dg u.U 0| < -lastD P.AR 0/2*u.U 0 := by
    rw [d_zero,zero_mul]
    exact mul_pos (half_pos (neg_pos.mpr P.AR_deriv)) u.positive
  have h₂ := (ha.abs.const_mul ε).add (hb.div_const 2)
  filter_upwards [u.identity,P.expansion u,continuousAt_fst.eventually (P.ratio hε),
    continuousAt_fst.eventually P.logs,continuousAt_fst.eventually P.slopes,
    u.smooth.continuousAt.eventually (lt_mem_nhds u.positive),hv.eventually_lt hw h₁,
    continuousAt_fst.eventually (h₂.eventually (gt_mem_nhds h))]
      with x he hd he' hl hs hu hv' hh hr hδ hz
  rw [he] at hz
  rw [hd]
  exact estimate (hl hr).tl (hl hr).tr hu hh hv' (he' hr) (P.d_pos hr) hδ hz
    (hs hr).1 (hs hr).2

end Setup
end CrossZero.Transition
