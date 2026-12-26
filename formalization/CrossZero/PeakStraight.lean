module

public import CrossZero.PeakEigen

@[expose] public section

/-! Simultaneous straightening of both separatrices. The inverse
only needs one scalar implicit function, of the sum of the distances. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c : ℝ} {e : Cap c a}

abbrev Node := Settings × ℝ × ℝ
def tip (a : ℝ) : Node := (ref a,0,0)
def footY (z : Node) : Family := (z.1,z.2.1)
def total (z : Node) : Family := (z.1,z.2.1+z.2.2)

@[fun_prop] lemma footY_c {n : ℕ∞ω} : ContDiff ℝ n footY := by unfold footY;fun_prop
@[fun_prop] lemma total_c {n : ℕ∞ω} : ContDiff ℝ n total := by unfold total;fun_prop
@[simp] lemma total_tip (a : ℝ) : total (tip a) = (ref a,0) := by simp [total,tip]

namespace Wings
variable (u : Wings e)

def space (x : Family) := u.f x-u.g x
def rect (z : Node) : Node := (z.1,z.2.2-u.g (footY z),u.f (footY z)-z.2.2)

lemma space_c : ContDiffAt ℝ 16 u.space (ref a,0) := u.right.smooth.sub u.left.smooth
@[simp] lemma space_zero (p : Settings) : u.space (p,0) = 0 := by
  simp [space,u.right.zero,u.left.zero]

lemma rect_c : ContDiffAt ℝ 16 u.rect (tip a) := by
  have hf := u.right.smooth.comp (tip a) (f := footY) footY_c.contDiffAt
  have hg := u.left.smooth.comp (tip a) (f := footY) footY_c.contDiffAt
  exact contDiffAt_fst.prodMk ((contDiffAt_snd.snd.sub hg).prodMk (hf.sub contDiffAt_snd.snd))

@[simp] lemma rect_tip : u.rect (tip a) = tip a := by
  simp [rect,tip,footY,u.right.zero,u.left.zero]

lemma total_rect (z : Node) : total (u.rect z) = (z.1,u.space (footY z)) := by
  simp only [total,rect,space,Prod.mk.injEq,true_and];ring

end Wings

structure Frame (e : Cap c a) extends Wings e where
  inv : Family → ℝ
  inv_c : ContDiffAt ℝ 16 inv (ref a,0)
  inv0 : inv (ref a,0) = 0
  inv_space : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), inv (x.1,toWings.space x) = x.2
  space_inv : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), toWings.space (x.1,inv x) = x.2

theorem frame (e : Cap c a) : Nonempty (Frame e) := by
  obtain ⟨u⟩ := wings e
  let F (z : Family × ℝ) := u.space (z.1.1,z.2)-z.1.2
  have hc : ContDiffAt ℝ 16 F ((ref a,0),0) :=
    (u.space_c.comp ((ref a,0),0) (f := fun z : Family × ℝ => (z.1.1,z.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hd : HasDerivAt (fun t => F ((ref a,0),t)) (pos a - -pos (-a)) 0 := by
    have ht := ((lastD_eq (n := 15) u.right.smooth).sub (lastD_eq (n := 15) u.left.smooth)).sub_const 0
    rw [u.right.slope,u.left.slope] at ht
    exact ht
  have hn := (sub_pos.mpr ((neg_neg_of_pos (pos_pos (-a))).trans (pos_pos a))).ne'
  obtain ⟨v,hv,hvc,hv',hu⟩ := implicit_finite (n := 16) (by decide) hc (by simp [F]) hd hn
  refine ⟨⟨u,v,hvc,hv,?_,hv'.mono (fun _ h => sub_eq_zero.mp h)⟩⟩
  have ht : Tendsto (fun x : Family => ((x.1,u.space x),x.2))
      (𝓝 (ref a,0)) (𝓝 ((ref a,0),0)) := by
    have hs : Tendsto u.space (𝓝 (ref a,0)) (𝓝 0) := by
      simpa only [u.space_zero] using u.space_c.continuousAt.tendsto
    exact (continuousAt_fst.prodMk_nhds hs).prodMk_nhds continuousAt_snd
  filter_upwards [ht.eventually hu] with x hx
  exact hx.mp (sub_self _)

namespace Frame
variable (u : Frame e)

def y (z : Node) := u.inv (total z)
def v (z : Node) := z.2.1+u.g (z.1,u.y z)
def back (z : Node) : Node := (z.1,u.y z,u.v z)
@[simp] lemma y_tip : u.y (tip a) = 0 := by rw [y,total_tip,u.inv0]
@[simp] lemma v_tip : u.v (tip a) = 0 := by simp only [v,u.y_tip];simp [tip,u.left.zero]
@[simp] lemma back_tip : u.back (tip a) = tip a := by rw [back,u.y_tip,u.v_tip];rfl

lemma y_c : ContDiffAt ℝ 16 u.y (tip a) := by
  have hc : ContDiffAt ℝ 16 u.inv (total (tip a)) := by rw [total_tip];exact u.inv_c
  exact hc.comp _ (f := total) total_c.contDiffAt

lemma v_c : ContDiffAt ℝ 16 u.v (tip a) := by
  have hc : ContDiffAt ℝ 16 u.g ((tip a).1,u.y (tip a)) := by rw [u.y_tip];exact u.left.smooth
  exact contDiffAt_snd.fst.add (hc.comp _ (f := fun z => (z.1,u.y z)) (contDiffAt_fst.prodMk u.y_c))

lemma back_c : ContDiffAt ℝ 16 u.back (tip a) := contDiffAt_fst.prodMk (u.y_c.prodMk u.v_c)

lemma back_t : Tendsto u.back (𝓝 (tip a)) (𝓝 (tip a)) := by
  simpa only [u.back_tip] using u.back_c.continuousAt.tendsto

lemma backward : ∀ᶠ z in 𝓝 (tip a), u.back (u.rect z) = z := by
  have ht : Tendsto footY (𝓝 (tip a)) (𝓝 (ref a,0)) := footY_c (n := 1) |>.continuous.continuousAt
  filter_upwards [ht.eventually u.inv_space] with z hz
  have he : u.y (u.rect z) = z.2.1 := by rw [y,u.total_rect];exact hz
  rw [back,v,he]
  simp [Wings.rect,footY]

lemma forward : ∀ᶠ z in 𝓝 (tip a), u.rect (u.back z) = z := by
  have ht : Tendsto total (𝓝 (tip a)) (𝓝 (ref a,0)) := by
    simpa only [total_tip] using (total_c (n := 1)).continuous.tendsto (tip a)
  filter_upwards [ht.eventually u.space_inv] with z hz
  change u.f (z.1,u.y z)-u.g (z.1,u.y z) = z.2.1+z.2.2 at hz
  refine Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) ?_)
  change u.f (z.1,u.y z) - (z.2.1+u.g (z.1,u.y z)) = z.2.2
  linarith

end Frame
end CrossZero.UpperArc.Peak
