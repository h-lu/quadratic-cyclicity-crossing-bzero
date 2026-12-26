module

public import CrossZero.AnchorVelocity

@[expose] public section

/-! With zero physical parameter velocities the ramified coordinate
varies on a fixed field, hence its height velocity is strictly negative. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}

variable {η : ℝ → ℝ} {dq : ℝ}

lemma top_neg (f : Shot w c v 1 J) (hm : 0 < p.m) (ht : 0 < t) :
    ∃ d < (0:ℝ), HasDerivAt (fun s => f.top (p,s)) d t := by
  have hj := f.power
  have hc := f.exit.scale
  have hh := ((((hasDerivAt_id' t).pow J).const_sub (f.e.E p)).div_const ((c*p.m)^2))
  exact ⟨_,by apply div_neg_of_neg_of_pos <;> first | apply neg_lt_zero.mpr;positivity | positivity,hh⟩

lemma vertical_speed (r : OnGraph f g σ h (t,η t)) (hη : HasDerivAt η 0 t)
    (hd : HasDerivAt (fun s => σ (input c h (s,η s))) 0 t)
    (hq : HasDerivAt (fun s => Q f σ h (s,η s)) dq t) : dq < 0 := by
  let x := X c σ h (t,η t)
  have hx : HasDerivAt (fun s => X c σ h (s,η s)) (0,1) t :=
    ((hasDerivAt_const t ((h/c,1) : Plane)).prodMk
      (((hasDerivAt_const t (-1:ℝ)).prodMk
        ((hη.const_mul (h/c)).congr_deriv (mul_zero _))).prodMk
        ((hasDerivAt_const t (0:ℝ)).prodMk hd))).prodMk (hasDerivAt_id' _)
  have hz : HasDerivAt (fun s => (x.1,s)) (0,1) t :=
    (hasDerivAt_const t x.1).prodMk (hasDerivAt_id' _)
  have hh := r.compare.height.hasFDerivAt
  have h₁ := hh.comp_hasDerivAt_of_eq t hx rfl
  have h₂ := hh.comp_hasDerivAt_of_eq t hz rfl
  obtain ⟨d,he,hv⟩ := top_neg f (show 0 < x.1.m from div_pos r.scale f.exit.scale) r.time
  exact (hq.unique h₁).trans_lt ((h₂.unique hv).trans_lt he)

def test (f : Shot w c v 1 J) (σ : Space → ℝ) (h : ℝ) (η : ℝ → ℝ) (s : ℝ) :=
  score f σ h (s,η s)

lemma at_zero (r : OnGraph f g σ h (t,η t)) (hη : DifferentiableAt ℝ η t)
    (he : ∀ᶠ s in 𝓝 t, eqD f σ h (s,η s) = 0)
    (hz : test f σ h η t = 0) : ∃ d < (0:ℝ), HasDerivAt (test f σ h η) d t := by
  let U := fun s => (s,η s)
  let D := fun s => σ (input c h (U s))
  let Y := fun s => Q f σ h (U s)
  have hU : DifferentiableAt ℝ U t := differentiableAt_id.prodMk hη
  have hc : DifferentiableAt ℝ D t :=
    ((r.drift.comp _ (input_c c h).contDiffAt).differentiableAt one_ne_zero).comp t (f := U) hU
  have hq : DifferentiableAt ℝ Y t := (r.coordinates.snd.differentiableAt one_ne_zero).comp t (f := U) hU
  have hs : DifferentiableAt ℝ (test f σ h η) t :=
    (r.score_c.differentiableAt one_ne_zero).comp t (f := U) hU
  have hp := r.triple he.self_of_nhds hz
  have hn := r.orient hp
  have hb := hη.hasDerivAt.const_mul h
  have hf : HasDerivAt (fun s => (P c σ h (U s)).f (Y s)) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (hU.continuousAt.eventually r.closes)
  have hD : HasDerivAt (fun s => eqD f σ h (U s)) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he
  obtain ⟨hb',hd',hv⟩ := rank_velocity (u := anchor h) (y := fun s => (h*η s,D s,Y s))
    hp r.rank hn (hb.prodMk (hc.hasDerivAt.prodMk hq.hasDerivAt))
    (hf.prodMk (hD.prodMk hs.hasDerivAt))
  have h₀ := (mul_eq_zero.mp hb').resolve_left r.scale.ne'
  have hneg := vertical_speed r (hη.hasDerivAt.congr_deriv h₀)
    (hc.hasDerivAt.congr_deriv hd') hq.hasDerivAt
  exact ⟨_,hv.trans_lt (mul_neg_of_pos_of_neg hn hneg),hs.hasDerivAt⟩

end CrossZero.Cusp.Anchor
