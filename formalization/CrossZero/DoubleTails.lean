module

public import CrossZero.DoubleFrontShape

@[expose] public section

/-! Exact centre identities and continuity of the two gate tails,
including at a possible loss of passage. -/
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

def live (x : Family) := h.active (swap x)
def level (x : Family) := h.Q (swap x)
def leftTail (x : Family) := w.tail c (fixedV v) (x.1,h.L f (swap x))
def rightTail (w : Weight b (N+1)) (x : Family) := w.tail c (fixedV v) (x.1.flip,h.R (swap x))

def first (e : ℝ) : Family := (ref 2,e)
def centerPt (e : ℝ) : Slice := (basePt 1 e,2)

lemma swap_first (e : ℝ) : swap (first e) = hub e := swap_limit ..
lemma swap_to (e : ℝ) : Tendsto swap (𝓝 (first e)) (𝓝 (hub e)) := by
  rw [← swap_first];exact (swap_c (r := 1)).continuous.tendsto _
lemma axis_to (c e : ℝ) : Tendsto (Center.axis c) (𝓝 (centerPt e)) (𝓝 (first e)) := by
  rw [show first e = Center.axis c (centerPt e) from (axis0 _ _ _ _).symm]
  exact axis_c _ _ _ _

lemma gates (hr : Station w c v (-2) 1) :
    ∀ᶠ x in 𝓝 (first e), h.live x →
      Gates w c v x.1 (h.level x) (h.L f (swap x)) (h.R (swap x)) ∧
      4 < h.level x ∧ (x.1.actual c).regular (h.level x) := by
  filter_upwards [(swap_to e).eventually (h.nearby f hr),
    (swap_to e).eventually (h.high f.station.exit.scale 4)] with x hx he ha
  have hg := (hx ha).1.gates
  have hh := he ha
  have hp : (swap x).1.flip = x.1 := Settings.flip_flip _
  rw [hp] at hg hh
  exact ⟨hg,hh⟩

lemma tails_c (hr : Station w c v (-2) 1) :
    ContDiffAt ℝ 9 (h.leftTail f) (first e) ∧
    ContDiffAt ℝ 9 (h.rightTail w) (first e) := by
  have hl := w.tail_c (Nat.succ_pos _) f.station.exit f.station.norm (y := 0) le_rfl
    (V := fixedV v) contDiffAt_const
  have hg := w.tail_c (Nat.succ_pos _) hr.exit hr.norm h.label
    (V := fixedV v) contDiffAt_const
  have hu : (first e).1.flip = baseP := Equator.flip_ref _
  have hh : h.L f (hub e) = 0 := by rw [L,h.clock0];exact UnitAt.zero _ _
  have hs := h.L_c f
  have ht := h.rc
  rw [← swap_first] at hs ht hh
  have hl' : ContDiffAt ℝ 9 (w.tail c (fixedV v)) ((first e).1,h.L f (swap (first e))) := by
    rw [hh];exact hl.of_le (by norm_num)
  have hg' : ContDiffAt ℝ 9 (w.tail c (fixedV v)) ((first e).1.flip,h.R (swap (first e))) := by
    rw [hu,swap_first];exact hg.of_le (by norm_num)
  exact ⟨hl'.comp _ (f := fun x : Family => (x.1,h.L f (swap x)))
      (contDiffAt_fst.prodMk ((hs.of_le (by norm_num)).comp _ (f := swap) swap_c.contDiffAt)),
    hg'.comp _ (f := fun x : Family => (x.1.flip,h.R (swap x)))
      (swap_c.contDiffAt.fst.prodMk ((ht.of_le (by norm_num)).comp _ (f := swap) swap_c.contDiffAt))⟩

def admission (h : Patch d b v e) :=
  ∀ᶠ y in 𝓝 (centerPt e), h.live (Center.axis c y) →
    ((Center.axis c y).1.actual c).passes (h.level (Center.axis c y))

lemma central (hr : Station w c v (-2) 1) :
    ∀ᶠ y in 𝓝 (centerPt e), h.live (Center.axis c y) →
    ((Center.axis c y).1.actual c).passes (h.level (Center.axis c y)) →
      h.leftTail f (Center.axis c y) = h.rightTail w (Center.axis c y) ∧
      ∀ a, ((Center.axis c y).1.actual c).D a =ᶠ[𝓝 (h.level (Center.axis c y))] fun _ => 0 := by
  have ht := axis_to c e
  have hv := (actual_c (r := 1) c).continuous.tendsto (atLimit 2 1)
  rw [actual_limit] at hv
  filter_upwards [ht.eventually (h.gates f hr),ht.fst_nhds.eventually (hv.eventually center_near),
    axis_phase f.station.exit.scale 2 1 e,ht.fst_nhds.eventually f.station.exit.floor_bounds,
    ((swap_to e).comp ht).fst_nhds.eventually hr.exit.floor_bounds]
    with y hg he ha hl hh hy hp
  obtain ⟨hg,hq,hv⟩ := hg hy
  have hm : y.1 ∈ cone := hy.1
  have h₀ := he (ha hm) rfl _ hq.le ((hg.open_iff hv).mp hp)
  have hu : ((Center.axis c y).1.actual c).f (h.level (Center.axis c y)) = 0 :=
    sub_eq_zero.mpr h₀.self_of_nhds
  have hr₀ : b.floor c (Center.axis c y).1.flip = 0 :=
    hh.1 (by change (Center.axis c y).1.flip.δ = 0;rw [Settings.flip_δ];exact neg_zero)
  rw [hg.value hp,passDelta,hl.1 rfl,hr₀,sub_self,zero_add] at hu
  exact ⟨sub_eq_zero.mp hu,test_zero h₀⟩

end Patch
end CrossZero.UpperArc.Double
