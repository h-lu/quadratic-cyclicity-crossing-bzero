module

public import CrossZero.CuspFixed

@[expose] public section

/-! At an open limiting turn pass all three equations through
the joint jet, including the derivative in the physical height. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc Realization
variable {K : Set BasePoint} {N n : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}

lemma Inner.retain [NeBot I] (s : Inner I A w z M) {Q : ℝ}
    (ht : Tendsto level I (𝓝 Q)) (ho : w.1.openTurn Q) : Retained w := by
  have hp := ho.1.1
  have he : Q⁻¹ = w.2 := tendsto_nhds_unique_of_eventuallyEq (ht.inv₀ hp.ne') s.recip
    (Eventually.of_forall fun _ => inv_inv _)
  have hq : level w = Q := by rw [level,← he,inv_inv]
  refine ⟨he.symm.trans_gt (inv_pos.mpr hp),?_⟩
  rw [hq,triple_iff]
  refine ⟨ho,tendsto_nhds_unique_of_eventuallyEq ((jet_analytic ho).continuousAt.tendsto.comp
    (s.physical.prodMk_nhds ht)) tendsto_const_nhds ?_⟩
  filter_upwards [s.solutions] with u hu
  exact (triple_iff.mp hu.2.2).2

lemma Inner.retain_chart [NeBot I] (s : Inner I A w z M) {H : Foot → ℝ}
    (hh : ContinuousAt H (zoom z)) (he : ∀ᶠ u in I, H (zoom (A u)) = level u)
    (ho : w.1.openTurn (H (zoom z))) : Retained w :=
  s.retain ((hh.tendsto.comp (((zoom_c (s := 1)).continuous.tendsto _).comp s.index)).congr' he) ho

def flux (W : Weight b (N+1)) (c v : ℝ) (Y S : Foot → ℝ) (x : Foot) :=
  dot (W.tail c (fixedV v)) (x.1,Y x)*S x

def signTest (W : Weight b (N+1)) (c v : ℝ) (Y R S T : Foot → ℝ) (x : Foot) :=
  flux W c v Y S x - flux W c v R T (UpperArc.swap x)

variable {Y R S G : Foot → ℝ}

lemma flux_c (hi : Inlet W c v (x.1,Y x)) (hy : ContinuousAt Y x)
    (hs : ContinuousAt S x) : ContinuousAt (flux W c v Y S) x := by
  have hc := (dot_c (n := n+1) hi.smooth).continuousAt
  exact (hc.comp (f := fun u : Foot => (u.1,Y u)) (x := x)
    (continuousAt_fst.prodMk hy)).mul hs

lemma flux_pos (hi : Inlet W c v (x.1,Y x)) (hs : 0 < S x) :
    0 < flux W c v Y S x ↔ ClearPath b c (x.1,Y x) :=
  (mul_pos_iff_of_pos_right hs).trans hi.iff_dot.symm

lemma test_log {d L R l r : ℝ} (hl : 0 < l) (hr : 0 < r) (hL : 0 < L) (hR : 0 < R)
    (he : d = -1*Real.log R- -1*Real.log L+1*(Real.log l-Real.log r)) :
    (0 ≤ d ↔ 0 ≤ L*l-R*r) ∧ (d = 0 ↔ L*l-R*r = 0) := by
  have hh : d = Real.log (L*l)-Real.log (R*r) := by
    rw [he,Real.log_mul hL.ne' hl.ne',Real.log_mul hR.ne' hr.ne']
    ring
  rw [hh,sub_nonneg,sub_nonneg,Real.log_le_log_iff (mul_pos hR hr) (mul_pos hL hl),
    sub_eq_zero,sub_eq_zero]
  exact ⟨Iff.rfl,⟨fun he => Real.log_injOn_pos (mul_pos hL hl) (mul_pos hR hr) he,
    congrArg Real.log⟩⟩

end CrossZero.Cusp
