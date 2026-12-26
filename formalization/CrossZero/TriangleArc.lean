module

public import CrossZero.TriangleLine

@[expose] public section

/-! Propagation of the line equation under a regular upper flight. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c k l y τ β a : ℝ} {z : Plane} {K : Set BasePoint} {n : ℕ}

open scoped unitInterval

lemma zero_along {F A : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hA : ContinuousOn A (Icc 0 r)) (hz : F 0 = 0)
    (hd : ∀ t ∈ Icc 0 r, HasDerivAt F (A t*F t) t) : F r = 0 := by
  obtain ⟨s,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr) hA
  let G := fun t => F t*Real.exp (-A s*t)
  have hg : ∀ t ∈ Icc 0 r, HasDerivAt G ((A t-A s)*G t) t := by
    intro t ht
    apply ((hd t ht).mul ((hasDerivAt_id' t).const_mul (-A s)).exp).congr_deriv
    unfold G
    ring
  have he := radial_rigidity (F := G) hr (by simp [G,hz])
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => ⟨_,hg t (Ioo_subset_Icc_self ht),by
      rw [mul_assoc,← sq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm (Ioo_subset_Icc_self ht))) (sq_nonneg _)⟩)
  exact (mul_eq_zero.mp he).resolve_right (Real.exp_pos _).ne'

namespace Bridge
variable {w : ℝ → Plane} {s : ℝ}

lemma on_triangle (h : Triangle c p τ β l) (hw : Arc (rhs c) (domain c) (p,s) z w)
    (hz : barrier τ l z = 0) : barrier τ l (w 1) = 0 := by
  let A (t : ℝ) := s/(w t).2*cofactor c p τ l (w t)
  have hc : ContinuousOn A I := by
    intro t ht
    have hp : 0 < (w t).2 := (sq_nonneg _).trans_lt (hw.mem t ht)
    have hh := (hw.ode t ht).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold A cofactor
    fun_prop (disch := exact hp.ne')
  refine zero_along (F := fun t => barrier τ l (w t)) zero_le_one hc (by rwa [hw.start]) ?_
  intro t ht
  apply ((jet_scale (h.jet (w t)) (s/(w t).2)).along (hw.ode t ht)).congr_deriv
  rw [smul_eq_mul,← mul_assoc]

end Bridge
end CrossZero.UpperArc
