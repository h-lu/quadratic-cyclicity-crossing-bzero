module

public import CrossZero.DoubleLanding

@[expose] public section

/-! The logarithmic rate of a smooth function vanishing simply,
with the smooth change of rate at the endpoint retained. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real

structure UnitAt (p : Settings) (e : ℝ) where
  A : Family → ℝ
  smooth : ContDiffAt ℝ 10 A (p,e)
  pos : 0 < A (p,e)
  rising : 0 < 1 + e*lastD A (p,e)/A (p,e)

namespace UnitAt
variable (h : UnitAt p e)

def L (x : Family) := x.2*h.A x
def rate (x : Family) := 1+x.2*lastD h.A x/h.A x
def logRate (x : Family) := log (h.rate x)
def change (x : Family) := x.2*lastD h.logRate x

@[simp] lemma zero (p' : Settings) : h.L (p',0) = 0 := by simp [L]
@[simp] lemma rate_zero (p' : Settings) : h.rate (p',0) = 1 := by simp [rate]
@[simp] lemma change_zero (p' : Settings) : h.change (p',0) = 0 := by simp [change]
lemma L_c : ContDiffAt ℝ 10 h.L (p,e) := contDiffAt_snd.mul h.smooth
lemma rate_c : ContDiffAt ℝ 9 h.rate (p,e) :=
  contDiffAt_const.add ((contDiffAt_snd.mul (lastD_smooth (n := 9) h.smooth)).div
    (h.smooth.of_le (by norm_num)) h.pos.ne')
lemma logRate_c : ContDiffAt ℝ 9 h.logRate (p,e) :=
  h.rate_c.log h.rising.ne'
lemma change_c : ContDiffAt ℝ 8 h.change (p,e) :=
  contDiffAt_snd.mul (lastD_smooth (n := 8) h.logRate_c)

lemma motion : ∀ᶠ x in 𝓝 (p,e), 0 < x.2 →
    0 < h.L x ∧ Motion id (fun t => h.L (x.1,t)) (fun t => h.rate (x.1,t)) x.2 ∧
      HasDerivAt (fun t => log (h.rate (x.1,t))) (h.change x/x.2) x.2 := by
  filter_upwards [h.smooth.eventually (by simp),h.logRate_c.eventually (by simp),
    h.smooth.continuousAt.eventually (lt_mem_nhds h.pos),
    h.rate_c.continuousAt.eventually (lt_mem_nhds (show 0 < h.rate (p,e) from h.rising))]
    with x hc hl hu hr hs
  refine ⟨mul_pos hs hu,⟨hs,hr,?_⟩,?_⟩
  · refine ((hasDerivAt_id' x.2).mul (lastD_eq (n := 9) hc)).congr_deriv ?_
    change 1*h.A x+x.2*lastD h.A x = h.L x*h.rate x/x.2
    unfold L rate
    field_simp
  rw [change,mul_div_cancel_left₀ _ hs.ne']
  exact lastD_eq (n := 8) hl

end UnitAt

namespace Sector.Timing
variable (d) (f : Leg w c v 2)

def turn (x : Family) : Family := (x.1.flip,d.τ x)
lemma turn0 : d.turn mark = tip 2 := by
  simp only [mark,turn,τ0,baseP,Equator.flip_ref,neg_neg,tip]
lemma turn_c : ContDiffAt ℝ 16 d.turn mark :=
  (swap_c.contDiffAt (x := mark)).fst.prodMk d.τ_c
lemma turn_t : Tendsto d.turn (𝓝 mark) (𝓝 (tip 2)) := by
  rw [← d.turn0];exact d.turn_c.continuousAt

def left : UnitAt baseP 0 where
  A x := d.E x*f.U (d.turn x)
  smooth := by
    have hh := f.smooth
    rw [← d.turn0] at hh
    exact (d.smooth.of_le (by norm_num)).mul (hh.comp _ (f := d.turn) (d.turn_c.of_le (by norm_num)))
  pos := by
    change 0 < d.E mark * f.U (d.turn mark)
    rw [d.turn0];exact mul_pos d.pos f.pos
  rising := by simp

lemma left_eq (x : Family) : (d.left f).L x = f.L (d.turn x) := by
  simp only [UnitAt.L,left,Leg.L,turn,τ,mul_assoc]

lemma in_gate : ∀ᶠ x in 𝓝 mark, 0 < x.1.m → 0 < x.2 →
    Gate w c v x.1.flip (top c (d.turn x)) ((d.left f).L x) := by
  filter_upwards [d.turn_t.eventually f.gate,d.smooth.continuousAt.eventually
    (lt_mem_nhds d.pos)] with x hx hp hm hs
  rw [d.left_eq]
  exact hx hm (mul_pos hs hp)

lemma high (L : ℝ) (hc : 0 < c) : ∀ᶠ x in 𝓝 mark, 0 < x.1.m → 0 < x.2 →
    L < top c (d.turn x) ∧ (x.1.flip.actual c).regular (top c (d.turn x)) := by
  filter_upwards [d.turn_t.eventually (Equator.high hc 2 L),
    d.smooth.continuousAt.eventually (lt_mem_nhds d.pos)] with x hx hp hm hs
  exact hx hm (mul_pos hs hp)

lemma descending (hc : 0 < c) : ∀ᶠ x in 𝓝 mark, 0 < x.1.m → 0 < x.2 →
    ∃ h < 0, HasDerivAt (fun t => top c (d.turn (x.1,t))) h x.2 := by
  filter_upwards [d.rate,d.smooth.continuousAt.eventually (lt_mem_nhds d.pos)]
    with x hx hp hm hs
  obtain ⟨a,ha,hd⟩ := top_deriv (x := d.turn x) hc hm (mul_pos hs hp)
  exact ⟨_,mul_neg_of_neg_of_pos ha hx.1,hd.comp x.2 (h := fun t => d.τ (x.1,t)) hx.2⟩

end Sector.Timing
end CrossZero.UpperArc.Double
