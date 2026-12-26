module

public import CrossZero.EquatorNormal

@[expose] public section

/-! The limiting reciprocal-height speed, for every nearby tilt
on the positive half-plane, follows by differentiating the exact
identity between the angular section and the limiting fast foot. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}

def Formula (f : Leg w c v a) (A t : ℝ) :=
  t*f.U (ref A,t) = foot A 1 (1/t) ∧
    f.rate (ref A,t) = cubic A 1 (foot A 1 (1/t))/(1+t)

lemma Leg.rebase (f : Leg w c v a) :
    ∀ᶠ z : Plane in 𝓝 (a,0), 0 < z.2 → Formula f z.1 z.2 := by
  have ht : Tendsto face (𝓝 (a,0)) (𝓝 (tip a)) := (face_c (r := 1)).continuous.tendsto _
  filter_upwards [ht.eventually (f.smooth.eventually (by simp)),
    ht.eventually (f.smooth.continuousAt.eventually (lt_mem_nhds f.pos)),
    eventually_eventually_nhds.mpr f.law] with z hc hp hl hs
  rcases z with ⟨A,t⟩
  change 0 < t at hs
  have he : t*f.U (ref A,t) = foot A 1 (1/t) := hl.self_of_nhds hs
  have hh := (show ContinuousAt (fun s => (A,s)) t by fun_prop).eventually hl
  have hd := (hasDerivAt_id' t).mul (lastD_eq (n := 9) (x := (ref A,t)) hc)
  have hv := (energy_ode A 1 (regular hs).E_pos).comp t (e_deriv hs)
  have hq := hd.unique (hv.congr_of_eventuallyEq (by
    filter_upwards [hh,lt_mem_nhds hs] with s hh' hs'
    exact hh' hs'))
  refine ⟨he,?_⟩
  change 1*f.U (ref A,t)+t*lastD f.U (ref A,t) =
    -foot A 1 (1/t)*cubic A 1 (foot A 1 (1/t))*(-1/(t*(1+t))) at hq
  change 0 < f.U (ref A,t) at hp
  rw [← he] at hq
  rw [rate,← he]
  field_simp at hq ⊢
  linarith

lemma Leg.formula (h : Formula f p.a s) (hd : p.δ = 0) (hk : p.k = 1) :
    f.reduced (0,p,s) = leading (p,foot p.a 1 (1/s)) ∧
      f.rate (zoom (0,p,s)) = cubic p.a 1 (foot p.a 1 (1/s))/(1+s) := by
  rw [Leg.reduced,Leg.Y,zoom_zero hd,hk,Leg.L]
  rw [show s*f.U (atLimit p.a 1,s) = _ from h.1,w.reduced_zero (Nat.succ_pos _)]
  exact ⟨rfl,h.2⟩

lemma numerator_face (hs : 0 < s) (hd : p.δ = 0) (hk : p.k = 1)
    (hl : Formula f p.a s) (hr : Formula g (-p.a) s) :
    s*numerator f g (0,p,s) = leadingN p (1/s) := by
  obtain ⟨hl₁,hl₂⟩ := Leg.formula hl hd hk
  obtain ⟨hr₁,hr₂⟩ := Leg.formula (p := p.flip) hr (by simp [hd]) hk
  rw [numerator,show revZ (0,p,s) = (0,p.flip,s) from rfl,sectionN,hl₁,hl₂,hr₁,hr₂,
    leadingN,Settings.flip_a,hk]
  simp only [scaleD,base,one_mul,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_mul,add_zero]
  field_simp
  ring

lemma den_face (hs : 0 < s) (hd : p.δ = 0) (hk : p.k = 1)
    (hl : Formula f p.a s) (hr : Formula g (-p.a) s) :
    s^2*den f g (0,p,s) = factorN p.a 1 (1/s) := by
  rw [den,revZ_zoom,zoom_zero hd,hk,swap_limit,factorN,← hl.1,← hr.1]
  unfold ref base
  field_simp
  ring

lemma H_face (hs : 0 < s) (hd : p.δ = 0) (hk : p.k = 1)
    (hl : Formula f p.a s) (hr : Formula g (-p.a) s) :
    factorN p.a 1 (1/s)*H f g (0,p,s) = leadingN p (1/s) := by
  have he := den_face hs hd hk hl hr
  have hn : 0 < den f g (0,p,s) :=
    pos_of_mul_pos_right (he.trans_gt ((regular hs).factorN_pos p.a)) (sq_nonneg _)
  rw [← he,pow_two,mul_assoc s s,mul_assoc s _,H_eq f g _ hn,numerator_face hs hd hk hl hr]

end CrossZero.UpperArc.Equator
