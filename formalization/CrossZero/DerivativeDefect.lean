module

public import CrossZero.UniformIteration

@[expose] public section

/-! A calculus of first-order remainder bounds. Iterating a strict
improvement of the bound proves differentiability of a section. -/
noncomputable section
open Filter Topology
namespace CrossZero.Fiber
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {x : E} {f : E → F} {g : F → G} {D : E →L[ℝ] F} {A : F →L[ℝ] G}
    {c r L B : ℝ}

def Approx (f : E → F) (D : E →L[ℝ] F) (x : E) (c : ℝ) :=
  ∀ ε > 0, ∀ᶠ y in 𝓝 x, ‖f y-f x-D (y-x)‖ ≤ (c+ε)*‖y-x‖

lemma approx_exact (h : HasFDerivAt f D x) : Approx f D x 0 := by
  intro ε hε
  rw [zero_add]
  exact h.isLittleO.def hε

lemma Approx.weaken (h : Approx f D x c) (hr : c ≤ r) : Approx f D x r := by
  intro ε hε
  filter_upwards [h ε hε] with y hy
  exact hy.trans (by gcongr)

lemma approx_initial (hf : Lip L f) (hD : ‖D‖ ≤ B) : Approx f D x (L+B) := by
  intro ε hε
  filter_upwards with y
  refine (norm_sub_le _ _).trans ((add_le_add (hf _ _) (D.le_of_opNorm_le hD _)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith

lemma Approx.pair {h : E → G} {U : E →L[ℝ] G} (hf : Approx f D x c) (hh : Approx h U x c) :
    Approx (fun y => (f y,h y)) (D.prod U) x c := by
  intro ε hε
  filter_upwards [hf _ hε,hh _ hε] with y hy hy'
  rw [Prod.norm_def]
  exact max_le hy hy'

lemma Approx.comp_bound (hg : Approx g A (f x) r) (hf : Approx f D x c)
    (hl : Lip L f) (hL : 0 ≤ L) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hb : ∀ y, ‖A (f y-f x-D (y-x))‖ ≤ B*‖f y-f x-D (y-x)‖) :
    Approx (fun y => g (f y)) (A.comp D) x (r*L+B*c) := by
  intro ε hε
  let t := ε/(1+|r|+L+B)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(1+|r|+L+B) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hf _ ht,hl.cont.continuousAt.eventually (hg _ ht)] with y hy hy'
  have h1 := hy'.trans (mul_le_mul_of_nonneg_left (hl _ _) (by positivity))
  have h2 := (hb y).trans (mul_le_mul_of_nonneg_left hy hB)
  have heq : g (f y)-g (f x)-(A.comp D) (y-x) =
      g (f y)-g (f x)-A (f y-f x) + A (f y-f x-D (y-x)) := by
    rw [map_sub A (f y-f x),ContinuousLinearMap.comp_apply]; abel
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_assoc,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [mul_nonneg ht.le (abs_nonneg r)]

lemma Approx.comp (hg : Approx g A (f x) r) (hf : Approx f D x c) (hl : Lip L f)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hb : ‖A‖ ≤ B) :
    Approx (fun y => g (f y)) (A.comp D) x (r*L+B*c) :=
  hg.comp_bound hf hl hL hr ((norm_nonneg _).trans hb) (fun _ => A.le_of_opNorm_le hb _)

lemma approx_iff (h : ∀ n : ℕ, Approx f D x (c * r^n)) (h0 : 0 ≤ r) (hr : r < 1) :
    HasFDerivAt f D x := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => c*r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr).const_mul c
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  simpa using h n _ (sub_pos.mpr hn)

end CrossZero.Fiber
