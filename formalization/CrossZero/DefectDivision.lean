module

public import CrossZero.SmoothSlope

@[expose] public section

/-! Division at the union of two centre loci. Only the values of
the original function on the loci in a specified parameter set are
needed. No identities on the opposite side of the scale face are used. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Defect
open Fiber

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {n : ℕ} {p : P} {a G A : ℝ}
abbrev Two (P : Type) := (P × ℝ) × ℝ
abbrev Three (P : Type) := Two P × ℝ

def exchange (x : Two P) : Two P := ((x.1.1,x.2),x.1.2)

omit [FiniteDimensional ℝ P] in
@[fun_prop] lemma exchange_c {r : ℕ∞ω} : ContDiff ℝ r (exchange (P := P)) := by
  unfold exchange;fun_prop

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma square (F : Two P → ℝ) (x : Two P) :
    x.1.2*x.2 * divide (divide F ∘ exchange) (exchange x) =
    F x-F (x.1,0) - (F ((x.1.1,0),x.2)-F ((x.1.1,0),0)) := by
  rw [mul_comm x.1.2,mul_assoc]
  have he := divide_mul (divide F ∘ exchange) (exchange x)
  change x.1.2 * divide (divide F ∘ exchange) (exchange x) =
    divide F x - divide F ((x.1.1,0),x.2) at he
  rw [he,mul_sub]
  exact congrArg₂ (· - ·) (divide_mul F x) (divide_mul F ((x.1.1,0),x.2))

lemma two_factors {F : Two P → ℝ} {s : Set P}
    (hc : ContDiffAt ℝ (n+3:ℕ) F ((p,a),G))
    (hz : ContDiffAt ℝ (n+3:ℕ) F ((p,a),0))
    (hG : ∀ᶠ x in 𝓝 ((p,a),G), x.1.1 ∈ s → F (x.1,0) = 0)
    (hA : a = 0 → ∀ᶠ x in 𝓝 ((p,a),G), x.1.1 ∈ s →
      F ((x.1.1,0),x.2) = 0 ∧ F ((x.1.1,0),0) = 0) :
    ∃ V : Two P → ℝ, ContDiffAt ℝ (n+1:ℕ) V ((p,a),G) ∧
      ∀ᶠ x in 𝓝 ((p,a),G), x.1.1 ∈ s → F x = x.1.2*x.2*V x := by
  have hd := divide_smooth (n := n+1) hc hz
  have he := (show ContinuousAt (fun x : Two P => x.1.2) ((p,a),G) by fun_prop)
  by_cases h : a = 0
  · subst a
    have hj := hd.comp ((p,G),(0:ℝ)) (f := exchange) exchange_c.contDiffAt
    have hu := divide_smooth_zero (n := n) hj
    refine ⟨divide (divide F ∘ exchange) ∘ exchange,
      hu.comp _ (f := exchange) exchange_c.contDiffAt,?_⟩
    filter_upwards [hG,hA rfl] with x hx hy hs
    rw [Function.comp_apply,square,hx hs,(hy hs).1,(hy hs).2]
    ring
  · refine ⟨fun x => divide F x/x.1.2,(hd.of_le (by simp)).div contDiffAt_fst.snd h,?_⟩
    filter_upwards [hG,he.eventually_ne h] with x hx hy hs
    have he' := divide_mul F x
    rw [hx hs,sub_zero] at he'
    rw [← he']
    field_simp

lemma three_factors {F : Three P → ℝ} {s : Set P}
    (hc : ContDiffAt ℝ (n+3:ℕ) F (((p,a),G),0))
    (hz : ContDiffAt ℝ (n+3:ℕ) F (((p,a),0),0))
    (hG : ∀ᶠ x : Two P in 𝓝 ((p,a),G), x.1.1 ∈ s → F ((x.1,0),0) = 0)
    (hA : a = 0 → ∀ᶠ x : Two P in 𝓝 ((p,a),G), x.1.1 ∈ s →
      F (((x.1.1,0),x.2),0) = 0 ∧ F (((x.1.1,0),0),0) = 0) :
    ∃ U V : Three P → ℝ, ContDiffAt ℝ (n+1:ℕ) U (((p,a),G),0) ∧
      ContDiffAt ℝ (n+1:ℕ) V (((p,a),G),0) ∧
      ∀ᶠ x in 𝓝 (((p,a),G),(0:ℝ)), x.1.1.1 ∈ s →
        F x = x.2*U x + x.1.1.2*x.1.2*V x := by
  let H (x : Two P) := F (x,0)
  have h₁ : ContDiffAt ℝ (n+3:ℕ) H ((p,a),G) :=
    hc.comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have h₂ : ContDiffAt ℝ (n+3:ℕ) H ((p,a),0) :=
    hz.comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨V,hV,he⟩ := two_factors h₁ h₂ hG hA
  refine ⟨divide F,V ∘ Prod.fst,(divide_smooth_zero (n := n+1) hc).of_le (by simp),
    hV.comp (((p,a),G),(0:ℝ)) (f := Prod.fst) contDiffAt_fst,?_⟩
  filter_upwards [continuousAt_fst.eventually he] with x hx hs
  rw [divide_mul,Function.comp_apply,← hx hs]
  unfold H;ring

end CrossZero.Defect
