module

public import CrossZero.GateComparison

@[expose] public section

/-! A nonsingular angular flight followed by the true horizontal
passage, with no lower bound on either slow velocity. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}

structure Leg (w : Weight b (N+1)) (c v a : ℝ) extends Profile b c v a where
  station : Station w c v a 1

lemma legs {b : Chart (outer M) (8+1)} (w : Weight b (N+1))
    (hM : 1 ≤ M) (hp : ‖ref a‖ < M) (ha : -2 < a) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Leg w c v a) := by
  filter_upwards [w.valid (Nat.succ_pos _) hM hp,profiles b hM hp ha] with c hw he
  obtain ⟨e,hn,ε,hε,hv⟩ := hw
  filter_upwards [he,Ioo_mem_nhdsGT hε] with v hl ht
  exact ⟨hl.some,e,hn,ε,Ioo_subset_Ioc_self ht,hv⟩

lemma tip_swap (a : ℝ) : swap (tip a) = tip (-a) := swap_limit ..
lemma swap_t (a : ℝ) : Tendsto swap (𝓝 (tip a)) (𝓝 (tip (-a))) := by
  rw [← tip_swap]
  exact (swap_c (r := 1)).continuous.tendsto _

namespace Leg
variable (f : Leg w c v a)

def L (x : Family) := x.2*f.U x
def entry (x : Family) : Foot := (x.1,f.L x)
def tail (x : Family) := w.tail c (fixedV v) (f.entry x)
def rate (x : Family) := 1+x.2*lastD f.U x/f.U x
def logRate (x : Family) := log (f.rate x)
def change (x : Family) := x.2*lastD f.logRate x

@[simp] lemma zero (p : Settings) : f.L (p,0) = 0 := by simp [L]
@[simp] lemma rate_zero (p : Settings) : f.rate (p,0) = 1 := by simp [rate]
@[simp] lemma change_zero (p : Settings) : f.change (p,0) = 0 := by simp [change]
lemma L_c : ContDiffAt ℝ 10 f.L (tip a) := contDiffAt_snd.mul f.smooth
lemma entry_c : ContDiffAt ℝ 10 f.entry (tip a) := contDiffAt_fst.prodMk f.L_c
lemma entry_tip : f.entry (tip a) = tip a := Prod.ext rfl (f.zero _)
lemma rate_c : ContDiffAt ℝ 9 f.rate (tip a) :=
  contDiffAt_const.add ((contDiffAt_snd.mul (lastD_smooth (n := 9) f.smooth)).div
    (f.smooth.of_le (by norm_num)) f.pos.ne')
lemma logRate_c : ContDiffAt ℝ 9 f.logRate (tip a) :=
  f.rate_c.log (by simp [tip])
lemma change_c : ContDiffAt ℝ 8 f.change (tip a) :=
  contDiffAt_snd.mul (lastD_smooth (n := 8) f.logRate_c)

lemma gate : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    Gate w c v x.1 (top c x) (f.L x) := by
  have he := f.entry_c.continuousAt.tendsto
  rw [f.entry_tip] at he
  filter_upwards [he.eventually (f.station.near (l := 0) le_rfl),
    f.smooth.continuousAt.eventually (lt_mem_nhds f.pos),f.flight] with x hx hp hh hm hs
  exact hx hm (mul_pos hs hp) _ (hh hm hs)

lemma motion : ∀ᶠ x in 𝓝 (tip a), 0 < x.2 →
    Motion id (fun t => f.L (x.1,t)) (fun t => f.rate (x.1,t)) x.2 ∧
      HasDerivAt (fun t => log (f.rate (x.1,t))) (f.change x/x.2) x.2 := by
  filter_upwards [f.smooth.eventually (by simp),f.logRate_c.eventually (by simp),
    f.smooth.continuousAt.eventually (lt_mem_nhds f.pos),
    f.rate_c.continuousAt.eventually (lt_mem_nhds (show 0 < f.rate (tip a) by simp [tip]))]
    with x hc hl hu hr hs
  refine ⟨⟨hs,hr,?_⟩,?_⟩
  · refine ((hasDerivAt_id' x.2).mul (lastD_eq (n := 9) hc)).congr_deriv ?_
    change 1*f.U x+x.2*lastD f.U x = f.L x*f.rate x/x.2
    unfold L rate
    field_simp

  rw [change,mul_div_cancel_left₀ _ hs.ne']
  exact lastD_eq (n := 8) hl

lemma small : ∃ R : Family → ℝ, ContDiffAt ℝ 9 R (tip a) ∧
    ∀ x : Family, f.tail x = x.1.m^(N+1) * R x := by
  have hi := w.remainder_c (Nat.succ_pos _) (Nat.succ_pos _) f.station.exit f.station.norm
    (y := 0) le_rfl (V := fixedV v) contDiffAt_const
  rw [← show f.entry (tip a) = (atLimit a 1,0) from f.entry_tip] at hi
  refine ⟨fun x => f.L x^(N+1)*w.remainder c (fixedV v) (f.entry x),
    ((f.L_c.of_le (by norm_num)).pow _).mul
      (hi.comp _ (f := f.entry) (f.entry_c.of_le (by norm_num))),fun x => ?_⟩
  rw [tail,w.split,entry,mul_pow,mul_assoc];rfl

end Leg
end CrossZero.UpperArc.Equator
