module

public import CrossZero.PathContact

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2

/-! Nondegeneracy is stated in the original parameter on a fixed
vertical section. The function D is the actual return displacement
and its time is the first positive intersection with the bottom. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
variable {p : Params} {Q a b c x y u v : ℝ}

def Nondegenerate (F : ℝ → Params) (B : ℝ) (Γ : Orbit) :=
  IsLimitCycle (F B).field Γ ∧ limitCycleMultiplicity (F B).field Γ = 2 ∧
  ∃ q : ℝ, bottomPt q ∈ Γ ∧ 0 < ((F B).field.eval (bottomPt q)).1 ∧
    ∃ D τ : ℝ × ℝ → ℝ,
      ContDiffAt ℝ (⊤ : ℕ∞) D (B,q) ∧ ContDiffAt ℝ (⊤ : ℕ∞) τ (B,q) ∧
      (∀ᶠ z in 𝓝 (B,q), Bottom (bottomPt z.2) ∧
        FirstHit (F z.1).field (bottomPt z.2) Bottom (τ z) (bottomPt (z.2+D z))) ∧
      D (B,q) = 0 ∧ deriv (fun t => D (B,t)) q = 0 ∧
      deriv (deriv (fun t => D (B,t))) q ≠ 0 ∧ deriv (fun t => D (t,q)) B < 0

theorem nondegenerate {F : ℝ → Params} {B H : ℝ → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) F) (hb : HasDerivAt B c x) (h₀ : 0 < c)
    (hH : DifferentiableAt ℝ H x)
    (h : (F (B x)).openTurn (H x)) (hQ : 1/2 < H x) (he : (F (B x)).f (H x) = 0)
    (h₁ : deriv (F (B x)).f (H x) = 0) (h₂ : deriv (deriv (F (B x)).f) (H x) ≠ 0)
    (hm : zeroOrder (F (B x)).f (H x) = 2)
    (hv : deriv (fun t => (F (B t)).f (H t)) x < 0) :
    Nondegenerate F (B x) ((F (B x)).rootOrbit (H x)) := by
  let p := F (B x)
  let q := p.FR (H x)
  have hr : p.root (H x) := ⟨h.1,h.passes,he⟩
  obtain ⟨hΓ,hΓ'⟩ := hr.orbit hQ.le
  have hmul := (h.order hQ he hΓ hΓ').1.trans hm
  have hpt : bottomPt q ∈ p.rootOrbit (H x) := by
    have hl := h.passes.hits.1.mem_of_start hΓ (hΓ.upper_mem hΓ')
    rw [show p.FL (H x) = q from sub_eq_zero.mp he] at hl
    exact hl
  have hx : 0 < (p.field.eval (bottomPt q)).1 := by
    have hl := h.2.2.2.2.2
    rw [h.2.2.endpoint] at hl
    exact hl
  obtain ⟨d⟩ := section_exists h hQ
  let m (z : ℝ × ℝ) := (F z.1,z.2)
  have hs : ContDiff ℝ (⊤ : ℕ∞) m := (hc.comp contDiff_fst).prodMk contDiff_snd
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (d.D ∘ m) (B x,q) := d.smooth.comp _ (f := m) hs.contDiffAt
  obtain ⟨hd₁,hd₂⟩ := d.transfer h h₁ h₂
  refine ⟨hΓ.limit_of_finite_order (by rw [hmul];exact ENat.natCast_lt_top 2),hmul,q,hpt,hx,d.D ∘ m,d.τ ∘ m,
    hd,d.time.comp _ (f := m) hs.contDiffAt,(hs.continuous.tendsto (B x,q)).eventually d.first,
    d.identity.self_of_nhds.trans he,hd₁,hd₂,?_⟩
  let u (t : ℝ) := (F (B t)).FR (H t)
  have hmap : DifferentiableAt ℝ (fun t => (F (B t),H t)) x :=
    (((hc.differentiable (by simp)) _).comp x hb.differentiableAt).prodMk hH
  have hu : DifferentiableAt ℝ u x :=
    (h.2.2.arrival_smooth.differentiableAt (by simp)).comp (f := fun t => (F (B t),H t)) x hmap
  apply parameter_transfer (g := B) (h := u) (W := d.D ∘ m) (hd.differentiableAt (by simp)) hb h₀ hu hd₁
  have hid : (fun t => (d.D ∘ m) (B t,u t)) =ᶠ[𝓝 x] fun t => (F (B t)).f (H t) :=
    hmap.continuousAt.eventually d.identity
  exact hid.deriv_eq.trans_lt hv

end CrossZero.Transition
