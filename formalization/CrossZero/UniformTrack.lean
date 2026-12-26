module

public import CrossZero.LinearTrack

@[expose] public section

/-! Uniform control of a compactly supported perturbation at every
starting point, including the unbounded complement of the compact set. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {R ε : ℝ}

structure Near (f : E → F) (L : E →L[ℝ] F) (n : ℕ) (R ε : ℝ) : Prop where
  smooth : ContDiff ℝ (n+1 : ℕ) f
  val : ∀ x, ‖f x-L x‖ ≤ ε
  der : ∀ x, ‖fderiv ℝ f x-L‖ ≤ ε
  away : ∀ x, R < ‖x‖ → fderiv ℝ f x = L

lemma near_linear [FiniteDimensional ℝ E] {f : ℝ × E → F} {L : E →L[ℝ] F}
    (hs : ∀ x, ContDiffAt ℝ (n+1 : ℕ) f (0,x))
    (h0 : ∀ x, f (0,x) = L x) (ha : ∀ a x, R < ‖x‖ → f (a,x) = L x)
    (hε : 0 < ε) : ∀ᶠ a in 𝓝 (0:ℝ), Near (fun x => f (a,x)) L n R ε := by
  let P (a : ℝ) (x : E) := ContDiffAt ℝ (n+1 : ℕ) (fun y => f (a,y)) x ∧
    ‖f (a,x)-L x‖ ≤ ε ∧ ‖fderiv ℝ (fun y => f (a,y)) x-L‖ ≤ ε
  have hi : ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ closedBall (0:E) R, P a x := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    have hd : ContinuousAt (fun q : ℝ × E => fderiv ℝ (fun y => f (q.1,y)) q.2) (0,x) := by
      have hm : ContDiffAt ℝ (n+1 : ℕ) (fun p : (ℝ × E) × E => f (p.1.1,p.2)) ((0,x),x) :=
        (hs x).comp (f := fun p : (ℝ × E) × E => (p.1.1,p.2)) ((0,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      exact (ContDiffAt.fderiv (f := fun q : ℝ × E => fun y => f (q.1,y))
        (g := Prod.snd) (m := 0) hm contDiffAt_snd (by simp)).continuousAt
    have hd0 : fderiv ℝ (fun y => f (0,y)) x = L := by
      rw [show (fun y => f (0,y)) = L from funext h0,L.hasFDerivAt.fderiv]
    have hd1 := (hd.sub (continuousAt_const (y := L))).norm.eventually
      (gt_mem_nhds (show ‖fderiv ℝ (fun y => f (0,y)) x-L‖ < ε by simpa [hd0] using hε))
    have hv := ((hs x).continuousAt.sub (L.continuous.continuousAt.comp continuousAt_snd)).norm.eventually
      (gt_mem_nhds (show ‖f (0,x)-L x‖ < ε by simpa [h0] using hε))
    filter_upwards [(hs x).eventually (by simp),hv,hd1] with q hq hv' hd'
    exact ⟨hq.comp (f := fun y => (q.1,y)) q.2 (contDiffAt_const.prodMk contDiffAt_id),le_of_lt hv',le_of_lt hd'⟩
  filter_upwards [hi] with a ha'
  have he (x : E) (hx : R < ‖x‖) : (fun y => f (a,y)) =ᶠ[𝓝 x] L :=
    (continuousAt_id.norm.eventually (lt_mem_nhds hx)).mono (ha a)
  have hder (x : E) (hx : R < ‖x‖) : fderiv ℝ (fun y => f (a,y)) x = L :=
    (he x hx).fderiv_eq.trans L.hasFDerivAt.fderiv
  have hp (x) : P a x := by
    rcases le_or_gt ‖x‖ R with hx|hx
    · exact ha' x (mem_closedBall_zero_iff.mpr hx)
    · exact ⟨L.contDiff.contDiffAt.congr_of_eventuallyEq (he x hx),
        by simpa [ha a x hx] using hε.le,by simpa [hder x hx] using hε.le⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun x => (hp x).1,fun x => (hp x).2.1,
    fun x => (hp x).2.2,hder⟩

variable {b : Base E} {W : ℝ × E × F → E × F} {T t : ℝ}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def point (W : ℝ × E × F → E × F) (T t : ℝ) (q : ℝ × E × F) :=
  track (fieldAt W q.1) T q.2 t

namespace Family
variable (h : Family b W n R)
include h

lemma existence (hT : 0 ≤ T) : ∀ᶠ a in 𝓝 (0:ℝ),
    ∀ z, Runs (fieldAt W a) T z (track (fieldAt W a) T z) := by
  have hi : ∀ᶠ a in 𝓝 (0:ℝ), ∀ z ∈ closedBall (0:E × F) (Real.exp T * R),
      Runs (fieldAt W a) T z (track (fieldAt W a) T z) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    exact (local_track (p := (0,z)) h.smooth h.global hT (h.zero _ _)).1
  filter_upwards [hi] with a ha z
  rcases le_or_gt ‖z‖ (Real.exp T * R) with hz|hz
  · exact ha z (mem_closedBall_zero_iff.mpr hz)
  · exact runs_track ⟨_,h.large a hz⟩

lemma at_zero (ht : t ∈ Icc 0 T) (z) : ContDiffAt ℝ (n+1 : ℕ) (point W T t) (0,z) :=
  (local_track (p := (0,z)) h.smooth h.global (ht.1.trans ht.2) (h.zero _ _)).2 t ht

lemma zero_eval (ht : t ∈ Icc 0 T) (z) : point W T t (0,z) = b.path z t :=
  (h.zero z T).eq_track (h.global _) ht

lemma large_eval (ht : t ∈ Icc 0 T) (a : ℝ) (z) (hz : Real.exp T * R < ‖z‖) :
    point W T t (a,z) = b.path z t :=
  (h.large a hz).eq_track (h.global _) ht

end Family
end CrossZero.Fiber
