module

public import CrossZero.HorizontalTrapped

@[expose] public section

/-! Closedness of the region in the physical plane. For a sequence
approaching projected U=0, the first coordinate tends to infinity.
Cross multiplication keeps the defining equations continuous. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber
variable {c t r u v ε : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

def test (z : Plane) (x : State) : Plane :=
  (z.1*(x.1*x.2.1.u),q z*den x.1 x.2.1-x.2.2)

lemma test_plane {z : Plane} {x : State} (hc : 0 < x.1) (hu : 0 < x.2.1.u)
    (hm : 0 < x.2.1.1.m) :
    test z x = (-1,0) ↔ z = plane x := by
  have hd := den_pos hc hu hm.le
  simp only [test,plane,q,Prod.ext_iff,sub_eq_zero]
  rw [eq_div_iff (mul_pos hc hu).ne',eq_sub_iff_add_eq,add_comm z.2,eq_div_iff hd.ne']

lemma backward_nonneg {x : State} (hx : b.Valid x) (hu : 0 ≤ x.2.1.u) :
    0 ≤ (b.back x).2.1.u := by
  have he := congrArg (fun z : State => z.2.1.u) hx.right
  change (b.back x).2.1.u*Real.exp (b.theta (b.back x)) = x.2.1.u at he
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp (hu.trans_eq he.symm)

lemma backward_strict {x : State} (hx : b.Valid x) (hu : 0 < (b.back x).2.1.u) :
    0 < x.2.1.u := by
  have hh := (b.rect_positive _).mpr hu
  rwa [hx.right] at hh

namespace Strip
variable (s : Strip b c p r ε)
include s

lemma chamber_iff (z : Plane) : z ∈ chamber b c p r ε ↔
    ∃ a ∈ Icc (0:ℝ) r ×ˢ Icc (-ε) ε, test z (b.back (liftPair c p a)) = (-1,0) := by
  constructor
  · rintro ⟨u,hu,v,hv,he⟩
    have hh := s.domain _ (Ioc_subset_Icc_self hu) _ hv
    refine ⟨(u,v),⟨Ioc_subset_Icc_self hu,hv⟩,?_⟩
    exact (test_plane (x := b.back (c,ray p u,v))
      (by rw [hh.back_base.1];exact s.scale) (hh.back_pos hu.1)
      (by rw [hh.back_base.2];exact s.ratio)).mpr he
  · rintro ⟨a,ha,he⟩
    let x := liftPair c p a
    have hh : b.Valid x := s.domain _ ha.1 _ ha.2
    have hu : 0 < (b.back x).2.1.u := by
      refine (backward_nonneg hh ha.1.1).lt_of_ne ?_
      intro hu
      have h1 : z.1*((b.back x).1*(b.back x).2.1.u) = -1 := congrArg Prod.fst he
      rw [← hu] at h1
      norm_num at h1
    refine ⟨a.1,⟨backward_strict hh hu,ha.1.2⟩,a.2,ha.2,?_⟩
    exact (test_plane (x := b.back x) (by rw [hh.back_base.1];exact s.scale) hu
      (by rw [hh.back_base.2];exact s.ratio)).mp he

lemma chamber_closed : IsClosed (chamber b c p r ε) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have he : ∀ᶠ z' in 𝓝 z, ∀ a ∈ Icc (0:ℝ) r ×ˢ Icc (-ε) ε,
      test z' (b.back (liftPair c p a)) ≠ (-1,0) := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro a ha
    have hh : b.Valid (liftPair c p a) := s.domain _ ha.1 _ ha.2
    have ht : ContinuousAt (fun x : Plane × Plane => liftPair c p x.2) (z,a) := by
      have hd := add_pos_of_pos_of_nonneg s.ratio ha.1.1
      exact continuousAt_const.prodMk ((continuousAt_const.prodMk (continuousAt_snd.fst.prodMk
        (continuousAt_const.div (continuousAt_const.add continuousAt_snd.fst) hd.ne'))).prodMk
          continuousAt_snd.snd)
    have hb : ContinuousAt (fun x : Plane × Plane => b.back (liftPair c p x.2)) (z,a) :=
      hh.reverse.continuousAt.comp (g := b.back) (f := fun x : Plane × Plane => liftPair c p x.2) ht
    have hc : Continuous (fun x : Plane × State => test x.1 x.2) := by
      unfold test den BasePoint.u Settings.m q
      fun_prop
    exact (hc.continuousAt.comp (f := fun x : Plane × Plane => (x.1,b.back (liftPair c p x.2)))
      (continuousAt_fst.prodMk hb)).eventually_ne (fun h => hz ((s.chamber_iff z).mpr ⟨a,ha,h⟩))
  filter_upwards [he] with w hw h
  obtain ⟨a,ha,hh⟩ := (s.chamber_iff _).mp h
  exact hw a ha hh

end Strip
end CrossZero.Horizontal
