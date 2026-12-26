module

public import CrossZero.CornerTest

@[expose] public section

/-! Exact multiplier and smoothness of the true turning height
at each interior label. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {a k c v Q ε l r t d : ℝ} {K : Set BasePoint} {n N : ℕ}
    {b : Chart K (n+1)} {w : Weight b (N+1)} {p : Settings}
variable {q y z u j m : ℝ → ℝ}


namespace Moving
variable {α β : ℝ}

lemma gradient_identity (hg : ∀ᶠ s in 𝓝 t, Moving w c v p q m y z u j s)
    (ho : (p.actual c).openTurn (q t)) (hd : 0 < d)
    (hl : HasDerivAt (fun s => Real.log (u s)) (α/m t) t)
    (hr : HasDerivAt (fun s => Real.log (j s)) (β/m t) t) :
    deriv ((p.actual c).D d) (q t) =
      -1/(deriv q t*m t*cap w c v d p (y t)*cap w c v d p.flip (z t)) * sectionN d
      (cap w c v d p (y t)) (cap w c v d p.flip (z t)) (u t) (j t) α β := by
  have h := hg.self_of_nhds
  obtain ⟨e,he,hq⟩ := h.height
  obtain ⟨h₁,h₂⟩ := pass_iff.mp ho.passes
  have ha := h.gates.left.cap_pos hd h₁
  have hb := h.gates.right.cap_pos hd h₂
  have hy := h.gates.left.J_deriv h₁ hd h.left
  have hz := h.gates.right.J_deriv h₂ hd h.right
  have hm := h.left.clock
  have hh := (((ho.D_smooth d).here.differentiableAt (by simp)).hasDerivAt.comp t hq)
  have ht := ((hz.sub hy).add ((hl.sub hr).const_mul d))
  have hv := hq.continuousAt.eventually ho.eventually
  have heq := hh.unique (ht.congr_of_eventuallyEq (by
    filter_upwards [eventually_eventually_nhds.mpr hg,hv] with s hs hi
    exact test hs hi d))
  rw [hq.deriv]
  unfold sectionN
  apply mul_right_cancel₀ he.ne
  rw [heq]
  field_simp [he.ne]
  ring

end Moving
end CrossZero.UpperArc

namespace CrossZero.UpperArc.Corner
open Horizontal Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}
variable {r : Frame c} {e : End c} {d : Factor e r.g}

lemma Ready.turn_c (h : Ready r d κ a p) (hw : r.Live d κ a (p,w)) :
    ContDiffAt ℝ 2 (fun t => r.turn d κ a (p,t)) w := by
  let T (u : ℝ) := r.turn d κ a (p,u)
  let F (z : Plane) := r.tag d (p,z.2)-κ*d.E (p,z.1)
  have ht := (h.solve hw).1
  have hf : ContDiffAt ℝ 2 F (w,T w) := by
    have h₁ := (r.tag_c d).of_le (by norm_num : (2:ℕ∞ω) ≤ 16)
    have h₂ := d.smooth.of_le (by norm_num : (2:ℕ∞ω) ≤ 16)
    unfold F;fun_prop
  have h₀ : F (w,T w) = 0 := sub_eq_zero.mpr (h.solve hw).2
  have hd := (lastD_eq (n := 15) (r.tag_c d).contDiffAt (x := (p,T w))).sub_const (κ*d.E (p,w))
  obtain ⟨f,_,hc,_,hh⟩ := implicit_finite (n := 2) (by decide) hf h₀ hd
    (h.deriv_pos (Ioo_subset_Ioc_self ht)).ne'
  have hy : ContinuousAt T w := (h.derivative hw).choose_spec.2.continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(continuousAt_id.prodMk hy).eventually hh,Ready.live_near hw] with u hu hh
  exact ((hu.mp (sub_eq_zero.mpr (h.solve hh).2))).symm

lemma Ready.level_c (h : Ready r d κ a p)
    (hw : r.Live d κ a (p,w)) : ContDiffAt ℝ 2 (fun t => r.level d κ a (p,t)) w := by
  have ht : 0 < r.turn d κ a (p,w) := (le_max_left ..).trans_lt (h.solve hw).1.1
  have hi : ContDiffAt ℝ 2 (fun _ : ℝ => (1:ℝ)) w := contDiffAt_const
  exact (hi.div (h.turn_c hw) ht.ne').div_const ((c*p.m)^2)

end CrossZero.UpperArc.Corner
