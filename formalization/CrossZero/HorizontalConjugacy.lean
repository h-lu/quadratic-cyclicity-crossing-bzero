module

public import CrossZero.HorizontalRates

@[expose] public section

/-! On any compact part of the interior there is a common tube
for both directions of the conjugacy. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero
namespace Fiber
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E} {F G : E → E}

lemma InverseAt.eventually (h : InverseAt F G n x) (hc : ContinuousAt F x) :
    ∀ᶠ z in 𝓝 x, InverseAt F G n z := by
  filter_upwards [hc.eventually (h.smooth.eventually (by simp)),
    eventually_eventually_nhds.mpr h.left,
    hc.eventually (eventually_eventually_nhds.mpr h.right)] with z hs hl hr
  exact ⟨hs,hl,hr⟩

end Fiber
namespace Horizontal
open Fiber
variable {y : BasePoint} {n : ℕ} {K L : Set BasePoint}

lemma uniform_state (hL : IsCompact L) {P : State → Prop}
    (h : ∀ y ∈ L, ∀ᶠ x in 𝓝 ((0:ℝ),y,(0:ℝ)), P x) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ y ∈ L, P (q.1,y,q.2) := by
  apply hL.eventually_forall_of_forall_eventually
  intro y hy
  exact (show ContinuousAt (fun r : (ℝ × ℝ) × BasePoint => (r.1.1,r.2,r.1.2)) (0,y)
    by fun_prop).eventually (h y hy)

namespace Chart
variable (b : Chart K n)

lemma back_c (hy : y ∈ K) : ContDiffAt ℝ (n+1:ℕ) b.back (0,y,0) := by
  simpa using (b.inverse_at hy).smooth

lemma back_zero (hy : y ∈ K) : b.back (0,y,0) = (0,y,0) := by
  simpa using (b.inverse_at hy).left.self_of_nhds

lemma law_at (hy : y ∈ interior K) : ∀ᶠ x in 𝓝 ((0:ℝ),y,(0:ℝ)),
    Jet b.rect x (field x) (b.model (b.rect x)) := by
  have hd := (subtract_c b.coeff_c).continuous
  have ht : Tendsto (fun z => ((subtract b.A z).1,(subtract b.A z).2.2))
      (𝓝 (0,y,0)) (𝓝 0) := by
    simpa using! (hd.fst.prodMk hd.snd.snd).tendsto (0,y,0)
  have hh : ∀ᶠ x : State in 𝓝 (0,y,0), x.2.1 ∈ K :=
    (show ContinuousAt (fun z : State => z.2.1) (0,y,0) by fun_prop).eventually
      (mem_interior_iff_mem_nhds.mp hy)
  filter_upwards [ht.eventually b.law,hh] with z hz h
  have he : insertGraph b.A ((subtract b.A z).1,z.2.1,(subtract b.A z).2.2) = z := cancel_insert b.A z
  simpa only [he] using hz z.2.1 h

lemma back_law_at (hy : y ∈ interior K) : ∀ᶠ x in 𝓝 ((0:ℝ),y,(0:ℝ)),
    b.rect (b.back x) = x ∧ Jet b.back x (b.model x) (field (b.back x)) := by
  have hy' := interior_subset hy
  have hi := b.inverse_at hy'
  have ht : Tendsto b.back (𝓝 (0,y,0)) (𝓝 (0,y,0)) := by
    simpa [b.back_zero hy'] using (b.back_c hy').continuousAt.tendsto
  have hr := hi.right
  rw [b.rect_zero] at hr
  filter_upwards [hr,ht.eventually (b.law_at hy),
    ht.eventually (hi.eventually (b.rect_c hy').continuousAt)] with x hx hd he
  exact ⟨hx,by simpa only [hx] using he.pullback hd⟩

structure Valid (x : State) : Prop where
  forward : Jet b.rect x (field x) (b.model (b.rect x))
  backward : Jet b.back x (b.model x) (field (b.back x))
  left : b.back (b.rect x) = x
  right : b.rect (b.back x) = x
  regular : ContDiffAt ℝ (n+1:ℕ) b.rect x
  reverse : ContDiffAt ℝ (n+1:ℕ) b.back x

lemma valid_at (hy : y ∈ interior K) : ∀ᶠ x in 𝓝 ((0:ℝ),y,(0:ℝ)), b.Valid x := by
  have hy' := interior_subset hy
  filter_upwards [b.law_at hy,b.back_law_at hy,(b.inverse_at hy').left,
    (b.rect_c hy').eventually (by simp),(b.back_c hy').eventually (by simp)]
    with x hf hb hl hr hs
  exact ⟨hf,hb.2,hl,hb.1,hr,hs⟩

theorem valid (hL : IsCompact L) (hi : L ⊆ interior K) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ∀ y ∈ L, b.Valid (q.1,y,q.2) :=
  uniform_state hL fun _ hy => b.valid_at (hi hy)

namespace Valid
variable {b} {x : State} (h : b.Valid x)
include h

lemma back_base :
    (b.back x).1 = x.1 ∧ (b.back x).2.1.1 = x.2.1.1 :=
  ⟨(b.rect_base _).1.symm.trans (congrArg Prod.fst h.right),
    (b.rect_base _).2.symm.trans (congrArg (fun z : State => z.2.1.1) h.right)⟩

lemma back_pos (hu : 0 < x.2.1.u) : 0 < (b.back x).2.1.u :=
  (b.rect_positive _).mp (by rwa [h.right])

lemma physical (hu : 0 < x.2.1.u) (hm : 0 < x.2.1.1.m) (hp : x.2.1.physical) :
    (b.back x).2.1.physical :=
  (b.rect_physical _ (by rwa [h.back_base.2]) (h.back_pos hu)).mp (by rwa [h.right])

lemma plane_back (hc : 0 < x.1) (hu : 0 < x.2.1.u) (hm : 0 < x.2.1.1.m)
    (hp : x.2.1.physical) :
    Jet (fun z => plane (b.back z)) x (b.model x)
      ((x.1*(b.back x).2.1.u) • (x.2.1.1.actual x.1).field.eval (plane (b.back x))) := by
  have hh := (plane_jet (c := (b.back x).1) (by rwa [h.back_base.1])
    (h.back_pos hu) (by rw [h.back_base.2]; exact hm.le) (h.physical hu hm hp)
    (b.back x).2.2).comp (f := b.back) h.backward
  change Jet _ _ _ (((b.back x).1*(b.back x).2.1.u) •
    ((b.back x).2.1.1.actual (b.back x).1).field.eval (plane (b.back x))) at hh
  rw [h.back_base.1,h.back_base.2] at hh
  exact hh

end Valid
end Chart
end Horizontal
end CrossZero
