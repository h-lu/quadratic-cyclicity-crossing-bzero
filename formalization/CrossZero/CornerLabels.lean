module

public import CrossZero.CornerFlight

@[expose] public section

/-! Incoming labels of an actual turn, and the common lower
endpoint for the two scalar maps. -/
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
def U (x : Family) := (r.f.rect (x.1,x.2,0)).2.1
def V (x : Family) := -(r.f.rect (x.1,x.2,0)).2.2

lemma rect_turn (x : Family) : r.f.rect (x.1,x.2,0) = (x.1,r.U x,-r.V x) :=
  Prod.ext rfl (Prod.ext rfl (neg_neg _).symm)

lemma turn_c : ContDiff ℝ 17 (fun x : Family => r.f.rect (x.1,x.2,0)) :=
  r.f.smooth_rect.comp (f := fun x : Family => (x.1,x.2,0)) (by fun_prop)
lemma U_c : ContDiff ℝ 17 r.U := r.turn_c.snd.fst
lemma V_c : ContDiff ℝ 17 r.V := r.turn_c.snd.snd.neg
@[simp] lemma U0 (p : Settings) : r.U (p,0) = 0 := zero_mul _
@[simp] lemma V0 : r.V tip = 0 := by
  change -(r.f.rect zeroX).2.2 = 0
  rw [r.f.rect0];exact neg_zero

lemma V_pos (h : 0 < H c x) : 0 < r.V x := by
  change 0 < -((0-r.g.curve x)*Real.exp (r.f.b (x.1,x.2,0)).2)
  rw [zero_sub,neg_mul,neg_neg]
  exact mul_pos (mul_pos h (r.g.pos _)) (Real.exp_pos _)

lemma rates0 : lastD r.U tip = 1 ∧ lastD r.V tip = 1 := by
  have hi : HasDerivAt (fun t : ℝ => (origin,t,(0:ℝ))) (0,1,0) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hu := (r.f.origin_jet 1 0).snd.fst.along (γ := fun t => (origin,t,(0:ℝ))) hi
  have hv := (r.f.origin_jet 1 0).snd.snd.neg.along (γ := fun t => (origin,t,(0:ℝ))) hi
  exact ⟨hu.deriv,hv.deriv.trans (by norm_num)⟩

lemma rates : ∀ᶠ x in 𝓝 tip, 0 < lastD r.U x ∧ 0 < lastD r.V x :=
  ((lastD_smooth (n := 16) r.U_c.contDiffAt).continuousAt.eventually
    (lt_mem_nhds (r.rates0.1.trans_gt one_pos))).and
    ((lastD_smooth (n := 16) r.V_c.contDiffAt).continuousAt.eventually
      (lt_mem_nhds (r.rates0.2.trans_gt one_pos)))

lemma fixed_edge (e : End c) : ∀ᶠ p in 𝓝 origin, r.U (p,e.edge p) = e.edge p := by
  filter_upwards [e.eq] with p hp
  rcases le_total 0 (e.τ p) with h|h
  · have hh := r.f.on_graph (p,e.τ p)
    rw [Graph.curve,hp,zero_mul] at hh
    rw [End.edge,max_eq_right h]
    exact congrArg (fun z : Bundle => z.2.1) hh
  rw [End.edge,max_eq_left h,r.U0]

lemma read_turn (hc : 0 < c) :
    ∀ᶠ x in 𝓝 tip, 0 < x.1.m → 0 < x.2 →
      r.read x.1 (r.U x) (-r.V x) = upperTurn x.1.δ (Equator.top c x) := by
  have ht : Tendsto (fun x : Family => (x.1,x.2,(0:ℝ))) (𝓝 tip) (𝓝 zeroX) :=
    (show ContinuousAt (fun x : Family => (x.1,x.2,(0:ℝ))) tip by fun_prop)
  filter_upwards [ht.eventually r.inv.left] with x hx hm hs
  rw [read,← r.rect_turn,hx]
  simp only [point,original,Peak.d,upperTurn,Equator.top,Prod.mk.injEq]
  rw [and_true]
  field_simp
  ring

end Frame

namespace Factor
variable (f : Factor e g)
@[simp] lemma E0 : f.E tip = 0 :=
  f.law.self_of_nhds.symm.trans (by simp)

lemma edge : ∀ᶠ p in 𝓝 origin, f.E (p,e.edge p) = 0 := by
  have ht : Tendsto (fun p => (p,e.edge p)) (𝓝 origin) (𝓝 tip) :=
    tendsto_id.prodMk_nhds e.edge_near
  filter_upwards [ht.eventually f.law] with p h
  rw [← h,End.M,End.edge]
  rcases le_total 0 (e.τ p) with h|h
  · rw [max_eq_right h];simp
  rw [max_eq_left h];simp

lemma slope : ∀ᶠ x in 𝓝 tip, e.edge x.1 < x.2 → 0 < f.E x ∧ 0 < lastD f.E x := by
  filter_upwards [f.law,f.positive,e.positive g] with x hh he hp ht
  obtain ⟨hl,hr⟩ := max_lt_iff.mp ht
  exact ⟨he ht,pos_of_mul_pos_right (hh.trans_gt (he ht))
    (mul_pos (mul_pos hl (sub_pos.mpr hr)) hp.2.2.1).le⟩

end Factor
end CrossZero.UpperArc.Corner
