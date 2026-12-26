module

public import CrossZero.ExitSection

@[expose] public section

/-! A single positive, smooth factor for the landing tail. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber Saddle
variable {c : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

namespace Chart
variable (b : Chart K n)

def tailFactor (c : ℝ) (z : Settings × ℝ) := divide (b.finish c) z
def floor (c : ℝ) (p : Settings) := b.finish c (p,0)

lemma finish_split (c : ℝ) (p : Settings) (w : ℝ) :
    b.finish c (p,w) = b.floor c p + w*b.tailFactor c (p,w) := by
  have hh := divide_mul (b.finish c) (p,w)
  exact (sub_eq_iff_eq_add.mp hh.symm).trans (add_comm _ _)

end Chart
namespace Exit
variable (e : Exit b c p)
include e

lemma flat_clear :
    ∀ᶠ x in 𝓝 (p,(0:ℝ)), Clear (x.1.actual c).field ((b.outlet c x).1,-1) := by
  let f := fun x : Settings × ℝ => ((b.mark c x).1,(0:ℝ))
  have hc : ContinuousAt f (p,0) := e.mark_c.continuousAt.fst.prodMk continuousAt_const
  have he : f (p,0) = (((0:Params),-1/c),0) := by simp [f,e.mark_base]
  have hh := (central_regular e.sign).2.2
  rw [← he] at hh
  simpa [f,ini,Chart.mark] using hc.eventually hh

lemma flat_sign :
    ∀ᶠ x in 𝓝 (p,(0:ℝ)),
      (x.1.δ = 0 → flat (x.1.actual c) (b.outlet c x).1 = 0) ∧
      (0 ≤ x.1.δ → 0 ≤ flat (x.1.actual c) (b.outlet c x).1) := by
  filter_upwards [e.flat_clear] with x hx
  exact L_sign (z := ((b.mark c x).1,0)) (by simpa [ini,Chart.mark] using hx) rfl

lemma floor_zero : b.floor c p = 0 := by
  rw [Chart.floor,Chart.finish,e.mark_base,L]
  rw [(central_regular e.sign).2.1]
  simp [q]

lemma derivative : lastD (b.finish c) (p,0) =
    b.unitFactor c (p,0) * heightFactor (b.mark c (p,0)) := by
  let g := fun x : Settings × ℝ => b.unitFactor c x*heightFactor (b.mark c x)
  have hg : ContDiffAt ℝ (n+1:ℕ) g (p,0) := by
    have h := central_factor_c e.sign n
    rw [← e.mark_base] at h
    exact e.unit_c.mul (h.comp _ (f := b.mark c) e.mark_c)
  have ht : ContinuousAt (fun w => (p,w)) (0:ℝ) := by fun_prop
  have he : (fun w => b.finish c (p,w)) =ᶠ[𝓝 (0:ℝ)] (fun w => w*g (p,w)) := by
    filter_upwards [e.mark_affine,ht.eventually e.flat_sign] with w hw hs
    have hf : flat (b.mark c (p,w)).1.1 (b.mark c (p,w)).1.2 = 0 := hs.1 e.drift
    rw [Chart.finish,central_split,hf,zero_add,hw,mul_assoc]
  have hd : HasDerivAt (fun w => b.finish c (p,w)) (g (p,0)) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ he
    exact ((hasDerivAt_id' _).mul (lastD_eq (n := n) hg)).congr_deriv (by simp)
  exact hd.deriv

lemma tail_positive : 0 < b.tailFactor c (p,0) := by
  rw [Chart.tailFactor,divide,ite_eq_left rfl,e.derivative]
  refine mul_pos e.unit_pos ?_
  rw [e.mark_base]
  exact central_factor_pos e.sign

lemma tail_c {m : ℕ} (hn : n = m+1) :
    ContDiffAt ℝ (m+1:ℕ) (b.tailFactor c) (p,0) := by
  subst n
  exact divide_smooth_zero e.finish_c

lemma tail_near (hn : 0 < n) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < b.tailFactor c z ∧
      ContDiffAt ℝ n (b.tailFactor c) z ∧ Clear (z.1.actual c).field (b.outlet c z) := by
  cases n with
  | zero => omega
  | succ m =>
    have hc := e.tail_c (m := m) rfl
    exact (hc.continuousAt.eventually (lt_mem_nhds e.tail_positive)).and
      ((hc.eventually (by simp)).and e.clear)

end Exit
end CrossZero.Horizontal
