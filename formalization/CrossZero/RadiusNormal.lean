module

public import CrossZero.RadiusGradient

@[expose] public section

/-! Differential on the full coefficient space at an even field. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

lemma along {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (h : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have he : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hh : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • v) := by
    rw [zero_smul,add_zero]
    exact h.hasFDerivAt
  exact hh.comp_hasDerivAt (f := fun t : ℝ => x+t • v) 0 he

def evenPart (V : QuadField) := sym (-V.p20) (project V)

lemma sym_line (β : ℝ) (z : Z) (V : QuadField) (t : ℝ) :
    sym β z + t • evenPart V = sym (β+t*(-V.p20)) (z+t • project V) := by
  ext <;> simp [sym,project,evenPart,Z.p,Z.l,Z.v,Z.r,Z.t]
  ring

lemma reflect_line (β : ℝ) (z : Z) (V : QuadField) (t : ℝ) :
    reflect (sym β z + t • V) = sym β z + t • reflect V := by
  ext <;> simp [sym,reflect]

lemma sym_sum (V : QuadField) : V + reflect V = (2 : ℝ) • evenPart V := by
  ext <;> simp [evenPart,project,sym,reflect,Z.p,Z.l,Z.v,Z.r,Z.t] <;> ring

lemma even_deriv {β : ℝ} {z : Z} (hd : DifferentiableAt ℝ sep (sym β z))
    (he : ∀ᶠ X in 𝓝 (sym β z), sep (reflect X) = sep X) (V : QuadField) :
    fderiv ℝ sep (sym β z) V = fderiv ℝ sep (sym β z) (evenPart V) := by
  have ht : Tendsto (fun t : ℝ => sym β z+t • V) (𝓝 0) (𝓝 (sym β z)) := by
    simpa using (show Continuous (fun t : ℝ => sym β z+t • V) by fun_prop).tendsto 0
  have h := along hd (reflect V)
  have hh := h.unique ((along hd V).congr_of_eventuallyEq (by
    filter_upwards [ht.eventually he] with t ht'
    rw [← reflect_line,ht']))
  have hv := congrArg (fderiv ℝ sep (sym β z)) (sym_sum V)
  rw [map_add,map_smul,hh,smul_eq_mul] at hv
  linarith

def normalValue (β : ℝ) (z : Z) (V : QuadField) :=
  dot (grad β z) (project V) - partialBeta β z * V.p20

lemma normal_deriv : ∀ᶠ x : ℝ × Z in 𝓝 (0,z₀), ∀ V : QuadField,
    fderiv ℝ sep (sym x.1 x.2) V = normalValue x.1 x.2 V := by
  filter_upwards [sym_limit.eventually (sep_smooth.eventually (by simp)),
    sym_limit.eventually (eventually_eventually_nhds.mpr sep_reflect),
    eventually_eventually_nhds.mpr sep_sym] with x hc he hs V
  have hd := hc.differentiableAt (by simp)
  rw [even_deriv hd he V]
  have hb : HasDerivAt (fun t : ℝ => x.1+t*(-V.p20)) (-V.p20) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (-V.p20)).const_add x.1)
  have hz : HasDerivAt (fun t : ℝ => x.2+t • project V) (project V) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (project V)).const_add x.2)
  have ht := hb.continuousAt.tendsto.prodMk_nhds hz.continuousAt.tendsto
  simp only [zero_mul,zero_smul,add_zero,Prod.mk.eta] at ht
  refine (along hd (evenPart V)).unique (((psi_deriv hb hz).congr_deriv ?_).congr_of_eventuallyEq ?_)
  · simp [normalValue]
    ring
  · filter_upwards [ht.eventually hs] with t h
    rw [sym_line]
    exact h

end CrossZero.Radius
