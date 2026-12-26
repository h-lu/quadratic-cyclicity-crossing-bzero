module

public import CrossZero.CornerMarks

@[expose] public section

/-! True closure and equality of the tests on the centre. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Center
variable {l τ β : ℝ} {i : Triangle.Info} {s₀ : Slice}

namespace Pair
variable (h : Pair W c v)

lemma central : ∀ᶠ x in 𝓝 mid, h.live (axis c x) →
    ((axis c x).1.actual c).openTurn (h.Q (axis c x)) ∧
    ((axis c x).1.actual c).f (h.Q (axis c x)) = 0 ∧
    ∀ d, ((axis c x).1.actual c).D d =ᶠ[𝓝 (h.Q (axis c x))] fun _ => 0 := by
  have ht := to_axis c
  have hh := ((actual_c (r := 1) c).continuous.tendsto (atLimit 1 0))
  rw [actual_limit] at hh
  filter_upwards [ht.eventually (h.opens 4),axis_phase h.scale 1 0 0,
    h.admitted,ht.fst_nhds.eventually (hh.eventually center_near)] with x hx he hp hc hm
  obtain ⟨hy,hu⟩ := hx hm
  have ho := hu.mp (hp hm)
  have hv := hc (he hm.1) rfl _ hy.le ho
  exact ⟨ho,sub_eq_zero.mpr hv.self_of_nhds,test_zero hv⟩

lemma vanish : ∀ᶠ x in 𝓝 mid, h.live (axis c x) → h.difference (axis c x) = 0 := by
  filter_upwards [h.central,(to_axis c).eventually h.split] with x hv he hm
  obtain ⟨ho,hz,_⟩ := hv hm
  have hh := (he hm ho.passes).symm.trans hz
  rwa [show (axis c x).1.δ = 0 from rfl,zero_mul,zero_add] at hh

end Pair

namespace End
variable (e : End c)

def measure (p : Settings) := e.W (p,0)
def direct (x : Family) : Family := (x.1,x.2*e.measure x.1)
def back (x : Family) : Family := (x.1,x.2/e.measure x.1)
def active (x : Family) := 0 < x.1.m ∧ max 0 (-x.1.k) < x.2

@[simp] lemma measure0 : e.measure origin = 1 := e.W_ref 0
@[simp] lemma direct0 : e.direct tip = tip := by simp [direct,tip]
@[simp] lemma back0 : e.back tip = tip := by simp [back,tip]
lemma measure_c : ContDiffAt ℝ 19 e.measure origin :=
  e.W_c.comp origin (f := fun p => (p,0)) (contDiffAt_id.prodMk contDiffAt_const)
lemma direct_c : ContDiffAt ℝ 19 e.direct tip := contDiffAt_fst.prodMk
  (contDiffAt_snd.mul (e.measure_c.comp tip (f := Prod.fst) contDiffAt_fst))
lemma back_c : ContDiffAt ℝ 19 e.back tip := contDiffAt_fst.prodMk
  (contDiffAt_snd.div (e.measure_c.comp tip (f := Prod.fst) contDiffAt_fst)
    (show e.measure origin ≠ 0 by simp))
lemma measure_pos : ∀ᶠ p in 𝓝 origin, 0 < e.measure p :=
  e.measure_c.continuousAt.eventually (lt_mem_nhds (e.measure0.trans_gt one_pos))

lemma rule : ∀ᶠ p in 𝓝 origin, ∀ t : ℝ,
    (e.edge p < t ↔ max 0 (-p.k) < t*e.measure p) := by
  filter_upwards [e.signed,e.measure_pos] with p he hp t
  change -p.k = e.τ p * e.measure p at he
  rw [End.edge,he,max_lt_iff,max_lt_iff,mul_pos_iff_of_pos_right hp,mul_lt_mul_iff_left₀ hp]
lemma access : ∀ᶠ x in 𝓝 tip, e.edge x.1 < x.2 → max 0 (-x.1.k) < (e.direct x).2 ∧
    e.back (e.direct x) = x := by
  filter_upwards [continuousAt_fst.eventually e.rule,continuousAt_fst.eventually e.measure_pos]
    with x he hp hx
  exact ⟨(he _).mp hx,Prod.ext rfl (mul_div_cancel_right₀ _ hp.ne')⟩

lemma physical : ∀ᶠ x in 𝓝 tip, max 0 (-x.1.k) < x.2 → e.edge x.1 < (e.back x).2 := by
  filter_upwards [continuousAt_fst.eventually e.rule,continuousAt_fst.eventually e.measure_pos]
    with x he hp hx
  apply (he _).mpr
  rwa [back,div_mul_cancel₀ _ hp.ne']

end End
end CrossZero.UpperArc.Corner
