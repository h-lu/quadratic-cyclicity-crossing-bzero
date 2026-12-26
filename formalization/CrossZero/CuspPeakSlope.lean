module

public import CrossZero.CuspPeakPrior

@[expose] public section

/-! The derivative in ramified time has the exact stationary
numerator with the sign reversed. No division by a terminal value. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w₀ : Record} {I : Filter Record} {A : Record → Zoom} {M t y : ℝ}

def peakD (f : Shot w c v a J) (z : Zoom) :=
  (UpperArc.field c z).D (scaleD c z) ∘ atQ f z

lemma peak_slope (h : Both f g (zoom z)) (hr : 0 < z.1) :
    ∃ q, HasDerivAt (peakD f z) q z.2.2 ∧
      z.2.2*q*(g.reduced (revZ z)*f.reduced z) = -(J:ℝ)*numerator f g z := by
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hr) _
  have ht : 0 < z.2.2 := h.left.good.time
  have h₁ := h.left.P_pos hd
  have h₂ := h.right.P_pos hd
  have hv := (h.right.action_partial hd).sub (h.left.action_partial hd)
  have he : g.reduced (revZ z) = g.P (scaleD c z) (UpperArc.swap (zoom z)) := by
    rw [g.P_eq (z := revZ z) hr (by rw [revZ_zoom];exact h.right),revZ_zoom]
    rfl
  refine ⟨_,hv.congr_of_eventuallyEq ?_,?_⟩
  · have hh : Tendsto (fun t => ((zoom z).1,t)) (𝓝 z.2.2) (𝓝 (zoom z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hh.eventually h.near] with t hh'
    rw [peakD,Function.comp_apply,← actual_zoom];exact hh'.action _
  rw [Peak.numerator,he,f.P_eq hr h.left,Peak.W]
  simp only [Shot.gradient,Shot.speed,Shot.delta,Shot.powZ,Shot.unit,revZ_zoom]
  rw [show (UpperArc.swap (zoom z)).2 = z.2.2 from rfl,
    show (zoom z).2 = z.2.2 from rfl]
  field_simp
  ring

def surplus (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  coeffL f g z*g.reduced (revZ z)-g.powZ (revZ z)*g.unit (revZ z)*f.shift z

lemma surplus_exact (hl : f.endpoint z = 0) :
    numerator f g z = -f.powZ z*surplus f g z := by
  rw [Peak.numerator,f.decompose,hl,zero_add,surplus,coeffL];ring

lemma surplus_near (h : Both f g (zoom z)) (hr : 0 < z.1)
    (hl : f.endpoint z = 0) {ε : ℝ}
    (he : ε*(g.reduced (revZ z)*f.shift z) ≤ (J:ℝ)*surplus f g z) :
    ∃ q, HasDerivAt (peakD f z) q z.2.2 ∧ ε ≤ z.2.2*q := by
  obtain ⟨q,hq,hv⟩ := peak_slope h hr
  refine ⟨q,hq,le_of_mul_le_mul_right ?_ (h.product_pos hr)⟩
  rw [hv,surplus_exact hl,f.decompose,hl,zero_add]
  have hp : 0 < f.powZ z := f.weight_pos h.left.good.time
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

end CrossZero.Cusp
