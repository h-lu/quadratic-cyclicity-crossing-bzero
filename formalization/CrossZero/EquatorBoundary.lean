module

public import CrossZero.EquatorFace
public import CrossZero.PeakIdeal

@[expose] public section

/-! Limit identities on the positive part of the zero-scale face,
including both center loci. All tilt variations are simultaneous. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}

variable (f g)

lemma rebase_both :
    ∀ᶠ z : Plane in 𝓝 (a,0), 0 < z.2 → Formula f z.1 z.2 ∧ Formula g (-z.1) z.2 := by
  have he : ContinuousAt (fun z : Plane => (-z.1,z.2)) (a,0) := by fun_prop
  filter_upwards [f.rebase,he.eventually g.rebase] with z hl hr hs
  exact ⟨hl hs,hr hs⟩

lemma bounded_face :
    ∀ᶠ z : Plane in 𝓝 (a,0), 0 < z.2 → ∀ G A,
      H f g (0,profile z.1 1 G A,z.2) = -A-z.1*G*slopeS z.1 1 (1/z.2) := by
  filter_upwards [rebase_both f g] with z hz hs G A
  apply mul_left_cancel₀ ((regular hs).factorN_pos z.1).ne'
  have he := H_face (p := profile z.1 1 G A) hs rfl rfl (hz hs).1 (hz hs).2
  rw [(regular hs).leadingN_one (p := profile z.1 1 G A) rfl,A₀_profile,C₀_profile] at he
  exact he

lemma large_face :
    ∀ᶠ z : Plane in 𝓝 (a,0), 0 < z.2 → ∀ β : ℝ,
      H f g (0,((0,z.1),(1,β),(1,0)),z.2) = -z.1*slopeS z.1 1 (1/z.2) := by
  filter_upwards [rebase_both f g] with z hz hs β
  let p : Settings := ((0,z.1),(1,β),(1,0))
  apply mul_left_cancel₀ ((regular hs).factorN_pos z.1).ne'
  have he := H_face (p := p) hs rfl rfl (hz hs).1 (hz hs).2
  rw [(regular hs).leadingN_zero (p := p) rfl rfl] at he
  exact he

lemma symmetric_num (hm : f.U = g.U) (hz : revZ z = z) : numerator f g z = 0 := by
  have hl : f.L = g.L := by unfold Leg.L;rw [hm]
  have hr : f.rate = g.rate := by unfold Leg.rate;rw [hm]
  have hc : f.change = g.change := by unfold Leg.change Leg.logRate;rw [hr]
  have he : f.reduced = g.reduced := by unfold Leg.reduced Leg.Y;rw [hl]
  simp [numerator,sectionN,hz,hr,hc,he]

lemma symmetric_H (hm : f.U = g.U) (hz : revZ z = z) (hs : 0 < z.2.2) : H f g z = 0 := by
  have he := Fiber.divide_mul (numerator f g ∘ moveTime) (putTime z)
  change z.2.2 * _ = numerator f g z-numerator f g (z.1,z.2.1,0) at he
  rw [symmetric_num f g hm hz,numerator_zero,sub_self] at he
  rw [H,(mul_eq_zero.mp he).resolve_left hs.ne',zero_div]

def central (f : Leg w c v a) (g : Leg w c v (-a)) (x : Data) := H f g (chartZ c x)

lemma central_c (G A : ℝ) :
    ContDiffAt ℝ 7 (central f g) (origin a 1 0 G A,0) := by
  have he := H_c f g (p := profile a 1 G A) rfl rfl rfl
  rw [← chartZ_origin c] at he
  exact he.comp _ (chartZ_c _ _ _ _ _ _ 7)

lemma central_face :
    ∀ᶠ z : Plane in 𝓝 (a,0), 0 < z.2 → ∀ G A,
      central f g (origin z.1 1 z.2 G A,0) = -A-z.1*G*slopeS z.1 1 (1/z.2) := by
  filter_upwards [bounded_face f g] with z hz hs G A
  rw [central,chartZ_origin,hz hs]

end CrossZero.UpperArc.Equator
