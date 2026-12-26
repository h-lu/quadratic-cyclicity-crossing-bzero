module

public import CrossZero.PoleAdjusted

@[expose] public section

/-! The residual ratio equals a constant minus a positive power
times a positive smooth factor, uniformly at every defect direction. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable (f : Leg w c v a) (g : Shot w c v (-a) l J)
variable {z : Zoom}
open Center Fiber
open Peak (atTime adjustTime Inside)
variable {G A m n : ℝ}

def den (y : Args) := U (E₀ g) y.1 - W g y * U (V₀ f g) (sample y)
def det (y : Args) :=
  U (E₀ g) y.1 * V (V₀ f g) (sample y) - V (E₀ g) y.1 * U (V₀ f g) (sample y)
def unit (y : Args) := det f g y / (U (E₀ g) y.1 * den f g y)
def ratio (y : Args) := V (E₀ g) y.1/U (E₀ g) y.1 - W g y * unit f g y

lemma positive (G A : ℝ) : ContDiffAt ℝ 5 (unit f g) (start a G A) ∧
    0 < unit f g (start a G A) ∧
    ∀ᶠ y in 𝓝 (start a G A), 0 < U (E₀ g) y.1 ∧ 0 < den f g y := by
  obtain ⟨hL,hB,hL₀,hB₀⟩ := (affine_E g).uv G A
  obtain ⟨hX,hY,hX₀,hY₀⟩ := (affine_V f g).uv G A
  obtain ⟨hw,hw'⟩ := W_c g G A
  let y := start a G A
  have hl := hL.comp y (f := @Prod.fst Input ℝ) contDiffAt_fst
  have hb := hB.comp y (f := @Prod.fst Input ℝ) contDiffAt_fst
  have hx := hX.comp y (f := sample) sample_c.contDiffAt
  have hy := hY.comp y (f := sample) sample_c.contDiffAt
  have hd : ContDiffAt ℝ 5 (den f g) y := hl.sub (hw.mul hx)
  have ht : ContDiffAt ℝ 5 (det f g) y := (hl.mul hy).sub (hb.mul hx)
  have hp : 0 < U (E₀ g) y.1 := hL₀.trans_gt g.e.ray.pos
  have hq : 0 < den f g y := by
    rw [den,show W g y = 0 from hw',zero_mul,_root_.sub_zero];exact hp
  have hv : 0 < det f g y := by
    rw [det,show y.1 = base a G A from rfl,show sample y = base a G A from rfl,hL₀,hB₀,hX₀,hY₀]
    have hh : 0 < 2*l-a := by rw [sub_eq_add_neg];exact g.e.ray.gap
    exact sub_pos.mpr ((show 1 * -g.f.A (tip (-a)) < 0 from
      mul_neg_of_pos_of_neg one_pos (neg_neg_of_pos g.f.positive)).trans
        (mul_pos g.e.ray.pos (mul_pos g.f.positive hh)))
  exact ⟨ht.div (hl.mul hd) (mul_pos hp hq).ne',div_pos hv (mul_pos hp hq),
    (hl.continuousAt.eventually (lt_mem_nhds hp)).and (hd.continuousAt.eventually (lt_mem_nhds hq))⟩

lemma expansion {y : Args} (hl : 0 < U (E₀ g) y.1) (hd : 0 < den f g y)
    (h₁ : rest (E₀ g) y.1.1 = 0) (h₂ : rest (V₀ f g) (sample y).1 = 0) (he : Small y.1) :
    comparison f g (atTime (chartZ c y.1.1) y.2) =
      -den f g y * (y.1.1.1.2 + y.1.1.1.1.2 * ratio f g y) := by
  have hi : den f g y * ratio f g y = V (E₀ g) y.1 - W g y * V (V₀ f g) (sample y) := by
    rw [ratio,unit]
    field_simp
    unfold den det
    ring
  have hh : Small (sample y) := he
  change -(E₀ g y.1.1) + W g y * V₀ f g (sample y).1 = _
  rw [parts _ he h₁,parts _ hh h₂,neg_mul,mul_add (den f g y),mul_left_comm (den f g y) y.1.1.1.1.2,hi,
    show (sample y).1.1.2 = y.1.1.1.2 from rfl,show (sample y).1.1.1.2 = y.1.1.1.1.2 from rfl]
  unfold den
  ring

end CrossZero.UpperArc.Pole
