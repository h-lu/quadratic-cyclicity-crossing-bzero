module

public import CrossZero.GateMotion

@[expose] public section

/-! The common clock in the two first-return derivatives cancels.
Only the logarithmic speeds of the two feet need be compared. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {a k c v Q ε l r t d : ℝ} {K : Set BasePoint} {n N : ℕ}
    {b : Chart K (n+1)} {w : Weight b (N+1)} {p : Settings}
variable {q y z u j m : ℝ → ℝ}

structure Moving (w : Weight b (N+1)) (c v : ℝ) (p : Settings)
    (q m y z u j : ℝ → ℝ) (t : ℝ) : Prop where
  gates : Gates w c v p (q t) (y t) (z t)
  left : Motion m y u t
  right : Motion m z j t
  height : ∃ d < 0, HasDerivAt q d t

def sectionN (d A B U V α β : ℝ) := V*A-U*B+d*B*A*(β-α)

namespace Moving
variable {α β : ℝ}

lemma test (hg : ∀ᶠ s in 𝓝 t, Moving w c v p q m y z u j s)
    (ho : (p.actual c).openTurn (q t)) (d : ℝ) :
    (p.actual c).D d (q t) = cost w c v d p.flip (z t)-cost w c v d p (y t)
      + d*(Real.log (u t)-Real.log (j t)) := by
  have h := hg.self_of_nhds
  obtain ⟨e,he,hq⟩ := h.height
  have hv := hq.continuousAt.eventually ho.eventually
  have hl := Gate.log_FL (w := w) (p := p) (y := y) (v := v)
    ((hg.and hv).mono fun _ hi => ⟨hi.1.gates.left,(pass_iff.mp hi.2.passes).1⟩)
      h.left hq he ho.slopes.1 d
  have hs := ho.slopes.2
  rw [FR_eq,← Settings.flip_actual] at hs
  have hr := Gate.log_FL (w := w) (p := p.flip) (y := z) (v := v)
    ((hg.and hv).mono fun _ hi => ⟨hi.1.gates.right,(pass_iff.mp hi.2.passes).2⟩)
      h.right hq he hs d
  rw [Params.D,FR_eq,← Settings.flip_actual,← neg_div_neg_eq,
    Real.log_div (neg_pos.mpr ho.slopes.1).ne' (neg_pos.mpr hs).ne',mul_sub,hl,hr]
  ring

lemma gradient (hg : ∀ᶠ s in 𝓝 t, Moving w c v p q m y z u j s)
    (ho : (p.actual c).openTurn (q t)) (hd : 0 < d)
    (hl : HasDerivAt (fun s => Real.log (u s)) (α/m t) t)
    (hr : HasDerivAt (fun s => Real.log (j s)) (β/m t) t) :
    ∃ e > 0, deriv ((p.actual c).D d) (q t) = e * sectionN d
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
  refine ⟨-1/(e*m t*cap w c v d p (y t)*cap w c v d p.flip (z t)),
    div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos he hm) ha) hb),?_⟩
  unfold sectionN
  apply mul_right_cancel₀ he.ne
  rw [heq]
  field_simp [he.ne]
  ring

end Moving
end CrossZero.UpperArc
