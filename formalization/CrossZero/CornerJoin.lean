module

public import CrossZero.CornerTiming

@[expose] public section

/-! Actual arcs from one and the same turn to the two fixed
sections, before proceeding to the horizontal chart. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

namespace Frame
variable (r : Frame c)

def entry (κ : ℝ) (x : Family) := r.read x.1 x.2 (-κ)
def out {e : End c} (d : Factor e r.g) (κ : ℝ) (x : Family) :=
  Params.reflect (point c x.1
    (r.back (x.1,κ,-(κ*x.2/d.E (x.1,κ)))).2)
def exit {e : End c} (d : Factor e r.g) (κ : ℝ) (x : Family) :=
  original (c*x.1.m) (r.out d κ x)

lemma exit_eq {e : End c} (d : Factor e r.g) (κ : ℝ) (x : Family) :
    r.exit d κ x = Params.reflect (r.read x.1 κ (-(κ*x.2/d.E (x.1,κ)))) := by
  simp [exit,out,Params.reflect,original,read,neg_div]
end Frame

namespace Ready
variable (h : Ready r d κ a p)
include h

lemma actual (hc : 0 < c) (hm : 0 < p.m) (hw : r.Live d κ a (p,w)) :
    (p.actual c).regular (r.level d κ a (p,w)) ∧
    Above (p.actual c).field (upperTurn p.δ (r.level d κ a (p,w))) (r.entry κ (p,w)) ∧
    Above (p.flip.actual c).field (upperTurn p.flip.δ (r.level d κ a (p,w)))
      (r.exit d κ (p,d.E (p,w))) := by
  let t := r.turn d κ a (p,w)
  obtain ⟨ht,he⟩ := h.solve hw
  have hi := Ioo_subset_Ioc_self ht
  obtain ⟨hu,hv,_,_,hp,hq⟩ := h.localTurn _ hi
  have ht' : 0 < t := (le_max_left ..).trans_lt ht.1
  have h₁ := h.pass hc hm hw.1.1 hu.le (h.before hw) (right_mem_Ioc.mpr h.scale)
    (y := r.V (p,t)) he.symm
  have h₂ := h.pass hc hm (h.angle hi).1 le_rfl hu (Ioo_subset_Ioc_self hv)
    (y := κ*d.E (p,w)/d.E (p,κ)) (he.trans
      (div_mul_cancel₀ _ (h.rate _ (right_mem_Ioc.mpr h.low)).1.ne').symm)
  rw [hq hm] at h₁ h₂
  refine ⟨(regular hc hm ht').mpr hp,backwards h₁,?_⟩
  rw [Frame.exit_eq]
  have hh := mirror h₂
  rw [show Params.reflect (upperTurn p.δ (Equator.top c (p,t))) =
      upperTurn p.flip.δ (Equator.top c (p,t)) by
      simp [Params.reflect,upperTurn,neg_div]] at hh
  exact hh

lemma hit (ht : t ∈ Ioo (e.edge p) a) :
    ∃ w, r.Live d κ a (p,w) ∧ r.level d κ a (p,w) = Equator.top c (p,t) ∧
      0 < w ∧ w < r.U (p,t) := by
  obtain ⟨w,hw,he⟩ := h.entrance ht
  exact ⟨w,hw,by rw [Frame.level,he],(le_max_left ..).trans_lt hw.1.1,he ▸ h.before hw⟩

end Ready
end CrossZero.UpperArc.Corner
