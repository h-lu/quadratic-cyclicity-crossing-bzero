module

public import CrossZero.DoubleResidual

@[expose] public section

/-! Flat physical drift at closures, independently of the
boundedness of the two rescaled lower coefficients. -/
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
variable {f : Leg w c v 2}
open Center
namespace Patch
variable (h : Patch d b v e) (f) {y : Slice}

def difference (x : Family) := h.leftTail f x - h.rightTail w x
def shift (b : Chart K (8+1)) (c : ℝ) (x : Family) :=
  b.floorFactor c x.1 + b.floorFactor c x.1.flip

lemma power (hr : Station w c v (-2) 1) :
    ∃ R : Family → ℝ, ContDiffAt ℝ 8 R (first e) ∧
      ∀ x : Family, h.difference f x = x.1.m^(N+1)*R x := by
  have hl := w.remainder_c (Nat.succ_pos _) (Nat.succ_pos _) f.station.exit f.station.norm
    (y := 0) le_rfl (V := fixedV v) contDiffAt_const
  have hg := w.remainder_c (Nat.succ_pos _) (Nat.succ_pos _) hr.exit hr.norm h.label
    (V := fixedV v) contDiffAt_const
  have hu : (first e).1.flip = baseP := Equator.flip_ref _
  have hh : h.L f (hub e) = 0 := by rw [L,h.clock0];exact UnitAt.zero _ _
  have hs := h.L_c f
  have ht := h.rc
  rw [← swap_first] at hs ht hh
  have hl' : ContDiffAt ℝ 8 (w.remainder c (fixedV v)) ((first e).1,h.L f (swap (first e))) := by
    rw [hh];exact hl.of_le (by norm_num)
  have hg' : ContDiffAt ℝ 8 (w.remainder c (fixedV v)) ((first e).1.flip,h.R (swap (first e))) := by
    rw [hu,swap_first];exact hg.of_le (by norm_num)
  let T (p : Settings) (u : ℝ) := u^(N+1) * w.remainder c (fixedV v) (p,u)
  have h₁ := (hs.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)).comp _ (f := swap) swap_c.contDiffAt
  have h₂ := (ht.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)).comp _ (f := swap) swap_c.contDiffAt
  refine ⟨fun x => T x.1 (h.L f (swap x))-T x.1.flip (h.R (swap x)),?_,fun x => ?_⟩
  · exact ((h₁.pow _).mul (hl'.comp _ (f := fun x : Family => (x.1,h.L f (swap x)))
      (contDiffAt_fst.prodMk h₁))).sub ((h₂.pow _).mul
        (hg'.comp _ (f := fun x : Family => (x.1.flip,h.R (swap x))) (swap_c.contDiffAt.fst.prodMk h₂)))
  · simp only [difference,leftTail,rightTail,T,w.split,Settings.flip_m,mul_pow,mul_sub,mul_assoc]

include f in
lemma shift_c (hr : Station w c v (-2) 1) :
    ContinuousAt (shift b c) (first e) ∧ 0 < shift b c (first e) := by
  have hi := hr.exit.factor_c (Nat.succ_pos _)
  rw [show atLimit (-2) 1 = (ref 2).flip from (Equator.flip_ref _).symm] at hi
  refine ⟨((f.station.exit.factor_c (Nat.succ_pos _)).continuousAt.comp
    (x := first e) (f := Prod.fst) continuousAt_fst).add
      (hi.continuousAt.comp (x := first e) (f := fun x : Family => x.1.flip)
        ((Settings.flip_c (n := 1)).continuous.continuousAt.comp (f := Prod.fst) continuousAt_fst)),?_⟩
  change 0 < b.floorFactor c (ref 2) + b.floorFactor c (ref 2).flip
  rw [Equator.flip_ref]
  exact add_pos (f.station.exit.factor_pos (Nat.succ_pos _)) (hr.exit.factor_pos (Nat.succ_pos _))

lemma split (hr : Station w c v (-2) 1) :
    ∀ᶠ x in 𝓝 (first e), h.live x → (x.1.actual c).passes (h.level x) →
      (x.1.actual c).f (h.level x) = x.1.δ * shift b c x + h.difference f x := by
  filter_upwards [continuousAt_fst.eventually f.station.exit.floor_split,
    (swap_to e).eventually (continuousAt_fst.eventually hr.exit.floor_split),
    h.gates f hr] with x hx hy hn hm ho
  change b.floor c x.1.flip = x.1.flip.δ*b.floorFactor c x.1.flip at hy
  have hv := (hn hm).1.value ho
  rw [hv,passDelta,hx,hy,Settings.flip_δ,shift,difference,leftTail,rightTail]
  ring

variable {w' : Weight b (N+2)}
lemma relative (f : Leg w' c v 2) (hr : Station w' c v (-2) 1) (hs : h.shared) (ha : h.admission) :
    ∀ᶠ x in 𝓝 (first e), h.live x → (x.1.actual c).passes (h.level x) →
      (x.1.actual c).f (h.level x) = 0 →
      |x.1.δ| ≤ (c*x.1.m)^N * (x.1.actual c).phaseDefect := by
  obtain ⟨R,hR,he⟩ := h.power f hr
  have hg : ∀ᶠ y in 𝓝 (centerPt e), h.live (Center.axis c y) → R (Center.axis c y) = 0 := by
    filter_upwards [ha,h.central f hr] with y hp hy hm
    have hz := sub_eq_zero.mpr (hy hm (hp hm)).1
    change h.difference f (Center.axis c y) = 0 at hz
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (pow_ne_zero _ (show 0 < (Center.axis c y).1.m from hm.1).ne')
  obtain ⟨A,G,W,hA,hG,hW,hf⟩ := h.composition hs (hR.of_le (by norm_num)) hg
  obtain ⟨hc,hp⟩ := shift_c f hr
  let L (x : Family) := shift b c x+x.1.m^(N+2)*W x
  have hl : ContinuousAt L (first e) :=
    hc.add ((continuousAt_fst.fst.fst.pow _).mul hW)
  have hl' : 0 < L (first e) := by simpa only [L,first,ref,m_limit,zero_pow (by omega : N+2 ≠ 0),
    zero_mul,add_zero] using hp
  filter_upwards [drift_near f.station.exit.scale N hl hA hG hl',hf,h.split f hr]
    with x hd h₁ h₂ hm ho hz
  apply hd hm.1
  rw [h₂ hm ho,he,h₁ hm] at hz
  unfold L
  linear_combination hz

end Patch
end CrossZero.UpperArc.Double
