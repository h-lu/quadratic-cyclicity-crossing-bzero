module

public import CrossZero.HorizontalBarrier

@[expose] public section

/-! Return local projected solutions to the plane using the positive
clock, without assuming a global flow for quadratic fields. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber
variable {c t r u v ε : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

def liftPair (c : ℝ) (p : Settings) (z : Plane) : State := (c,ray p z.1,z.2)

lemma lift_deriv {f : ℝ → Plane} (hm : 0 < p.m) (hu : 0 < (f t).1)
    (hd : HasDerivAt f (pairField b c p (f t)) t) :
    HasDerivAt (fun s => liftPair c p (f s)) (b.model (liftPair c p (f t))) t := by
  have hx : HasDerivAt (fun s => (f s).1) (b.heightSpeed c p (f t).1) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hy : HasDerivAt (fun s => (f s).2) (-b.decay (c,ray p (f t).1)*(f t).2) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hr := (ray_jet hm.le hu).scomp (h := fun s => (f s).1) t hx
  rw [Chart.heightSpeed,smul_smul,mul_right_comm,mul_inv_cancel₀ hu.ne',one_mul] at hr
  rw [Chart.model_eq]
  exact (hasDerivAt_const _ _).prodMk (hr.prodMk hy)

def chamber (b : Chart K n) (c : ℝ) (p : Settings) (r ε : ℝ) : Set Plane :=
  {z | ∃ u ∈ Ioc (0:ℝ) r, ∃ v ∈ Icc (-ε) ε, z = b.read c p u v}

namespace Strip
variable (s : Strip b c p r ε)
include s

lemma chamber_negative {z : Plane} (hz : z ∈ chamber b c p r ε) : z.1 < 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hz
  exact s.read_neg hu hv

lemma stay_piece (h : b.heightSpeed c p r ≤ 0) {z : Plane} (hz : z ∈ chamber b c p r ε) :
    ∃ T > 0, ∃ γ, Segment (p.actual c).field γ T ∧ γ 0 = z ∧
      ∀ t ∈ Icc 0 T, γ t ∈ chamber b c p r ε := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hz
  obtain ⟨f,d,hd,h0,hf⟩ := s.barrier_piece h hu hv
  let X (t) := liftPair c p (f t)
  let a (t) := c*(b.back (X t)).2.1.u
  let γ (t) := plane (b.back (X t))
  have hvd (t) (ht : t ∈ Icc (0:ℝ) d) : b.Valid (X t) :=
    s.domain _ (Ioc_subset_Icc_self (hf _ ht).2.1) _ (hf _ ht).2.2
  have hj (t) (ht : t ∈ Icc (0:ℝ) d) : HasDerivAt X (b.model (X t)) t :=
    lift_deriv s.ratio (hf _ ht).2.1.1 (hf _ ht).1
  have hp (t) (ht : t ∈ Icc (0:ℝ) d) : 0 < a t :=
    mul_pos s.scale ((hvd _ ht).back_pos (hf _ ht).2.1.1)
  have hc : ContinuousOn a (Icc 0 d) := by
    intro t ht
    exact (continuousAt_const.mul ((hvd _ ht).reverse.continuousAt.comp
      (hj _ ht).continuousAt).snd.fst.snd.fst).continuousWithinAt
  have hg (t) (ht : t ∈ Icc (0:ℝ) d) :
      HasDerivAt γ (a t • (p.actual c).field.eval (γ t)) t :=
    ((hvd _ ht).plane_back s.scale (hf _ ht).2.1.1 s.ratio
      (ray_physical p (f t).1)).along (hj _ ht)
  obtain ⟨T,hT,η,hη,h₀,_,he⟩ := Saddle.reclock_Icc hd hp hc hg
  refine ⟨T,hT,η,hη,?_,fun t ht => ?_⟩
  · simpa [γ,X,h0,liftPair,Chart.read] using h₀
  obtain ⟨t',ht',he',_⟩ := he _ ht
  exact ⟨_,(hf _ ht').2.1,_,(hf _ ht').2.2,he'⟩

end Strip
end CrossZero.Horizontal
