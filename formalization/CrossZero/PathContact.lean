module

public import CrossZero.PathSection

@[expose] public section

/-! Two chain rules for nondegeneracy on a fixed bottom section. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
variable {p : Params} {Q a b c x y u v : ℝ}

lemma contact_transfer {f g h : ℝ → ℝ} (he : f =ᶠ[𝓝 x] g ∘ h)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g (h x)) (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (hp : deriv h x ≠ 0) (h₁ : deriv f x = 0) (h₂ : deriv (deriv f) x ≠ 0) :
    deriv g (h x) = 0 ∧ deriv (deriv g) (h x) ≠ 0 := by
  have hc := hg.of_le (by simp : (2:ℕ∞ω) ≤ ↑(⊤:ℕ∞))
  have hd := hh.of_le (by simp : (2:ℕ∞ω) ≤ ↑(⊤:ℕ∞))
  have hv := hd.differentiableAt (by norm_num)
  have hr : deriv f =ᶠ[𝓝 x] (deriv g ∘ h) * deriv h := by
    filter_upwards [he.deriv,hv.continuousAt.eventually (hc.eventually (by simp)),
      hd.eventually (by simp)] with t ht hi hj
    rw [ht,deriv_comp t (hi.differentiableAt (by norm_num)) (hj.differentiableAt (by norm_num))]
    rfl
  have h₀ := (mul_eq_zero.mp (show deriv g (h x)*deriv h x = 0 from
    hr.self_of_nhds.symm.trans h₁)).resolve_right hp
  refine ⟨h₀,fun hz => h₂ ?_⟩
  have hD := (hc.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hE := (hd.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [hr.deriv_eq,deriv_mul (hD.comp x hv) hE,deriv_comp x hD hv,Function.comp_apply,h₀,hz]
  ring

lemma parameter_transfer {W : ℝ × ℝ → ℝ} {g h : ℝ → ℝ}
    (hw : DifferentiableAt ℝ W (g x,h x))
    (hg : HasDerivAt g c x) (hc : 0 < c) (hh : DifferentiableAt ℝ h x)
    (h₀ : deriv (fun y => W (g x,y)) (h x) = 0)
    (h₁ : deriv (fun t => W (g t,h t)) x < 0) :
    deriv (fun t => W (t,h x)) (g x) < 0 := by
  let L := fderiv ℝ W (g x,h x)
  have hz : L (0,1) = 0 := ((hw.hasFDerivAt.comp_hasDerivAt (h x)
    ((hasDerivAt_const _ (g x)).prodMk (hasDerivAt_id' _))).deriv).symm.trans h₀
  have hu : L (c,deriv h x) < 0 :=
    (hw.hasFDerivAt.comp_hasDerivAt x (hg.prodMk hh.hasDerivAt)).deriv.symm.trans_lt h₁
  have hr : deriv (fun t => W (t,h x)) (g x) = L (1,0) :=
    (hw.hasFDerivAt.comp_hasDerivAt (g x)
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (h x)))).deriv
  rw [hr]
  rw [show (c,deriv h x) = c • ((1,0):ℝ × ℝ) + deriv h x • ((0,1):ℝ × ℝ)
    by ext <;>simp,map_add,map_smul,map_smul,hz,smul_zero,add_zero,smul_eq_mul] at hu
  exact neg_of_mul_neg_right hu hc.le

lemma Section.transfer (d : Section p Q) (h : p.openTurn Q) (hd : deriv p.f Q = 0)
    (hh : deriv (deriv p.f) Q ≠ 0) :
    deriv (fun y => d.D (p,y)) (p.FR Q) = 0 ∧
    deriv (deriv (fun y => d.D (p,y))) (p.FR Q) ≠ 0 := by
  have ht : Tendsto (fun t => (p,t)) (𝓝 Q) (𝓝 (p,Q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact contact_transfer (f := p.f) (g := fun y => d.D (p,y)) (h := p.FR)
    ((ht.eventually d.identity).mono fun _ he => he.symm)
    (d.smooth.comp _ (f := fun y => (p,y)) (by fun_prop))
    h.2.2.smooth_at.1 h.slopes.2.ne hd hh

end CrossZero.Transition
