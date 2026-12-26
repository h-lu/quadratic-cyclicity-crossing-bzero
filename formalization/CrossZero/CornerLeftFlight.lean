module

public import CrossZero.CornerLeft

@[expose] public section

/-! Recover the original left trajectory and propagate the exact
line equation through the regular part of the flight. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

open scoped unitInterval

def pos (c : ℝ) (x : Family) (z : Plane) := point c x.1 (scale x z)
def clock (s a : ℝ) (z : Plane) := a/D z.2*(s*z.1)
variable {γ : ℝ → Plane}

lemma pos_jet (hs : 0 < x.2) (hz : 0 < z.1) :
    Jet (pos c x) z (flow c ((x,a),z)) (clock x.2 a z • scaled c x.1 (pos c x z)) := by
  have h : 0 < (scale x z).1 := mul_pos hs hz
  have hd := (UpperArc.jet_scale (point_jet (c := c) x.1 h) (-a/D z.2)).comp
    (f := scale x) (x := z) (scale_jet c x a z)
  rw [smul_smul,neg_div,neg_mul_neg] at hd
  exact hd

variable (h : Arc (flow c) (domain c) (x,a) z γ)
include h

lemma clock_cont (t : ℝ) (ht : t ∈ I) : ContinuousAt (fun t => clock x.2 a (γ t)) t := by
  have hn := (D_pos (h.mem _ ht).2.1).ne'
  have hc := (h.ode _ ht).continuousAt
  exact (continuousAt_const.div (hc.snd.mul (hc.snd.sub continuousAt_const)) hn).mul
    (continuousAt_const.mul hc.fst)

lemma arc (hc : 0 < c) (hm : 0 < x.1.m) (hs : 0 < x.2) (ha : 0 < a) :
    Above (x.1.actual c).field (original (c*x.1.m) (pos c x z))
      (original (c*x.1.m) (pos c x (γ 1))) := by
  let A (t : ℝ) := clock x.2 a (γ t)*(c*x.1.m)
  let Y (t : ℝ) := original (c*x.1.m) (pos c x (γ t))
  have hp (t) (ht : t ∈ I) : 0 < A t := by
    exact mul_pos (mul_pos (div_pos ha (D_pos (h.mem _ ht).2.1))
      (mul_pos hs (h.mem _ ht).1)) (mul_pos hc hm)
  have hd (t) (ht : t ∈ I) : HasDerivAt Y (A t • (x.1.actual c).field.eval (Y t)) t := by
    have hj := (pos_jet (c := c) (a := a) hs (h.mem _ ht).1).along (h.ode _ ht)
    unfold A
    rw [mul_smul]
    exact (UpperArc.jet_scale (original_jet hc hm _) _).along hj
  obtain ⟨R,hR,η,hη,h₀,h₁,he⟩ := reclock hp
    (fun t ht => ((clock_cont h t ht).mul continuousAt_const).continuousWithinAt) hd
  refine ⟨R,hR,η,hη,?_,h₁,?_⟩
  · rw [h₀];unfold Y;rw [h.start]
  intro t ht
  obtain ⟨s,hs',he'⟩ := he _ ht
  rw [he']
  unfold Y
  rw [original_q,one_lt_div (pow_pos (mul_pos hc hm) 2)]
  exact (lt_div_iff₀ (mul_pos hs (h.mem _ hs').1)).mpr (h.mem _ hs').2.2

lemma on_line {τ β l : ℝ} (hs : 0 < x.2) (ho : Triangle c x.1 τ β l)
    (hz : barrier τ l (pos c x z) = 0) : barrier τ l (pos c x (γ 1)) = 0 := by
  let Y (t : ℝ) := pos c x (γ t)
  let A (t : ℝ) := clock x.2 a (γ t)*cofactor c x.1 τ l (Y t)
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt Y (clock x.2 a (γ t) • scaled c x.1 (Y t)) t :=
    (pos_jet (c := c) (a := a) hs (h.mem _ ht).1).along (h.ode _ ht)
  have hc : ContinuousOn A I := by
    intro t ht
    have hh := (hd t ht).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply (clock_cont h t ht).mul
    unfold cofactor
    fun_prop
  refine zero_along (F := fun t => barrier τ l (Y t)) zero_le_one hc
    (by unfold Y;rw [h.start,hz]) ?_
  intro t ht
  apply ((UpperArc.jet_scale (ho.jet (Y t)) (clock x.2 a (γ t))).along (hd t ht)).congr_deriv
  rw [smul_eq_mul,← mul_assoc]

end Left
end CrossZero.UpperArc.Corner
