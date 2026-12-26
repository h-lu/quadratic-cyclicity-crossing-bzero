module

public import CrossZero.PeakBranch

@[expose] public section

/-! The invariant graphs at the actual moving equilibrium have
the true eigenvalue slopes. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c s : ℝ} {e : Cap c a} {f : Family → ℝ}

namespace Cap.Branch
variable (h : e.Branch s f)
include h

lemma eigen : ∀ᶠ p in 𝓝 (ref a), (lastD f (p,0))^2 =
    e.H (p,0)+e.A (p,0)*lastD f (p,0) := by
  have ht : Tendsto (fun p : Settings => (p,(0:ℝ))) (𝓝 (ref a)) (𝓝 (ref a,0)) :=
    continuousAt_id.prodMk continuousAt_const
  obtain ⟨hH,hA,hC⟩ := e.smooth_all
  have hm := lastD_smooth (n := 15) h.smooth
  filter_upwards [ht.eventually (h.smooth.eventually (by simp)),
    ht.eventually (hm.eventually (by simp)),ht.eventually (eventually_eventually_nhds.mpr h.invariant),
    ht.eventually (hH.eventually (by simp)),ht.eventually (hA.eventually (by simp)),
    ht.eventually (hC.eventually (by simp))] with p hf hg hi h₁ h₂ h₃
  have hp : Tendsto (fun t : ℝ => (p,t)) (𝓝 0) (𝓝 (p,0)) := continuousAt_const.prodMk continuousAt_id
  have hd := lastD_eq (n := 15) (x := (p,0)) hf
  have hl := (lastD_eq (n := 14) (x := (p,0)) hg).mul hd
  have hr := (((hasDerivAt_id' (0:ℝ)).mul (lastD_eq (n := 15) (x := (p,0)) h₁)).add
    ((lastD_eq (n := 15) (x := (p,0)) h₂).mul hd)).add
    ((lastD_eq (n := 15) (x := (p,0)) h₃).mul (hd.pow 2))
  have he := hr.unique (hl.congr_of_eventuallyEq
    (EventuallyEq.symm (show (fun t => lastD f (p,t)*f (p,t)) =ᶠ[𝓝 0]
      (fun t => e.acc p t (f (p,t))) from hp.eventually hi)))
  simpa [h.zero,sq] using he.symm

lemma unit : ∃ u : Family → ℝ, ContDiffAt ℝ 15 u (ref a,0) ∧ u (ref a,0) = s ∧
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), f x = x.2*u x := by
  obtain ⟨u,he,hc,hu⟩ := factor_last (n := 14) h.smooth
  exact ⟨u,hc,he.trans h.slope,hu.mono fun x hx => by simpa only [h.zero,zero_add] using hx⟩

end Cap.Branch

structure Wings (e : Cap c a) where
  f : Family → ℝ
  g : Family → ℝ
  right : e.Branch (pos a) f
  left : e.Branch (-pos (-a)) g

theorem wings (e : Cap c a) : Nonempty (Wings e) := by
  obtain ⟨f,hf⟩ := e.branch (pos_eq a)
  have hn : (-pos (-a))^2 = 1+a*(-pos (-a)) := by rw [neg_sq,pos_eq];ring
  obtain ⟨g,hg⟩ := e.branch hn
  exact ⟨⟨f,g,hf,hg⟩⟩

namespace Wings
variable (u : Wings e)

lemma signs : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < lastD u.f x ∧ lastD u.g x < 0 :=
  ((lastD_smooth (n := 15) u.right.smooth).continuousAt.eventually
    (lt_mem_nhds (u.right.slope.trans_gt (pos_pos a)))).and
  ((lastD_smooth (n := 15) u.left.smooth).continuousAt.eventually
    (gt_mem_nhds (u.left.slope.trans_lt (neg_neg_of_pos (pos_pos (-a))))))

lemma spectrum : ∀ᶠ p in 𝓝 (ref a), 0 < lastD u.f (p,0) ∧ lastD u.g (p,0) < 0 ∧
    lastD u.f (p,0)+lastD u.g (p,0) = e.A (p,0) ∧
    lastD u.f (p,0)*lastD u.g (p,0) = -e.H (p,0) := by
  have ht : Tendsto (fun p : Settings => (p,(0:ℝ))) (𝓝 (ref a)) (𝓝 (ref a,0)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [u.right.eigen,u.left.eigen,ht.eventually u.signs] with p hf hg hs
  have hn := sub_ne_zero.mpr (hs.2.trans hs.1).ne'
  have he : lastD u.f (p,0)+lastD u.g (p,0) = e.A (p,0) :=
    mul_left_cancel₀ hn (by nlinarith)
  refine ⟨hs.1,hs.2,he,?_⟩
  rw [← he] at hf
  nlinarith

end Wings
end CrossZero.UpperArc.Peak
