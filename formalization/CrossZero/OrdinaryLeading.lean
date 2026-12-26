module

public import CrossZero.OrdinaryMean

@[expose] public section

/-! Differential form of the leading comparison. Here p.b is
the negative of the parameter c in the paper. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {e t : ℝ} {p : Settings}

def potential (p : Settings) (e : ℝ) := initial p (root p.a p.k e)
def quotient (p : Settings) (e : ℝ) := D p.a p.k (root p.a p.k e)/dual p (root p.a p.k e)
def D₀ (p : Settings) (e : ℝ) := potential p.flip e - potential p e
def A₀ (p : Settings) := p.b + p.a
def C₀ (p : Settings) := p.a*(p.g-p.k)

@[simp] lemma potential_zero (p : Settings) : potential p 0 = 0 := by simp [potential]
@[simp] lemma D₀_zero (p : Settings) : D₀ p 0 = 0 := by simp [D₀]

lemma Along.potential_c (h : Along p e) : ContinuousAt (potential p) e :=
  (initial_c 0 (root_nonneg _ _ _) h).continuousAt.comp
    (f := fun t => (p,root p.a p.k t)) (continuousAt_const.prodMk (root_continuous' _ _).continuousAt)

lemma deriv_initial (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, 0 < dual p s) :
    HasDerivAt (initial p) (inverseRate p t) t := by
  have hd : Continuous (dual p) := by unfold dual;fun_prop
  have ho : IsOpen {s | 0 < dual p s} := isOpen_lt continuous_const hd
  have hc : ContinuousOn (inverseRate p) {s | 0 < dual p s} :=
    continuousOn_id.div hd.continuousOn (fun s hs => (show 0 < dual p s from hs).ne')
  have hh := h t (right_mem_Icc.mpr ht)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (show Icc 0 t ⊆ _ from fun _ hs => h _ hs)).intervalIntegrable_of_Icc ht)
    (hc.stronglyMeasurableAtFilter ho _ hh) (hc.continuousAt (ho.mem_nhds hh))

lemma Along.potential_deriv (h : Along p e) (he : 0 < e) :
    HasDerivAt (potential p) (quotient p e) e := by
  have ht := root_pos p.a p.k he
  refine ((deriv_initial ht.le h).comp e (root_deriv p.a p.k he)).congr_deriv ?_
  unfold quotient inverseRate
  have hh := h.pos
  field_simp

lemma leading_formula {a k b g r l s : ℝ} (h : a*s*(1+k*r*l) = a*r*l+r-l) :
    D (-a) k r*(1-b*l+g*l^2) - D a k l*(1-(-b)*r+g*r^2) =
      -(b+a)*((r+l)*(1+k*r*l)) - (a*(g-k))*((r+l)*(1+k*r*l)*s) := by
  unfold D
  linear_combination (r+l)*(g-k)*h

lemma Safe.leading (h : Safe p e) (he : 0 < e) :
    quotient p.flip e - quotient p e = -A₀ p*density p e - C₀ p*moment p e := by
  have hh := leading_formula (b := p.b) (g := p.g)
    ((eq_div_iff (roots_pos p.a p.k he).ne').mp (S₁_mul_root p.a p.k he))
  have hr := h.2.pos
  have hl := h.1.pos
  rw [moment,ratioAt_eq p he,density,quotient,quotient,
    div_sub_div _ _ hr.ne' hl.ne',← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,
    ← sub_div,mul_comm (dual p.flip _) (D _ _ _)]
  exact congrArg (· / denW (p,e)) hh

theorem Safe.D₀_deriv (h : Safe p e) (he : 0 < e) :
    HasDerivAt (D₀ p) (-A₀ p*density p e - C₀ p*moment p e) e :=
  ((h.2.potential_deriv he).sub (h.1.potential_deriv he)).congr_deriv (h.leading he)

lemma Safe.D₀_on (h : Safe p e) : ContinuousOn (D₀ p) (Icc 0 e) :=
  fun _ ht => ((h.2.below ht.2).potential_c.sub (h.1.below ht.2).potential_c).continuousWithinAt

theorem Safe.D₀_eq (h : Safe p e) (he : 0 ≤ e) :
    D₀ p e = -A₀ p*mass p e - C₀ p*firstMoment p e := by
  have hl := h.density_on.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) he
  have hr := h.moment_on.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) he
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he h.D₀_on
    (f' := fun t => -A₀ p*density p t-C₀ p*moment p t)
    (fun t ht => (h.below ht.2.le).D₀_deriv ht.1)
    ((hl.const_mul _).sub (hr.const_mul _))
  rw [D₀_zero,_root_.sub_zero,intervalIntegral.integral_sub (hl.const_mul _) (hr.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  exact hi.symm

end CrossZero.UpperArc
