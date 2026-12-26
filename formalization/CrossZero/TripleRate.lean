module

public import CrossZero.TripleGap

@[expose] public section

/-! Logarithmic rate in the upper saddle chart. Keeping the
product of the two reduced speeds avoids division at a stop. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

variable {t l : ℝ} {z : Zoom} {Z : ι → Zoom} {q : Settings}
open Peak
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

def peakB (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  scaleD c z * (g.reduced (revZ z) * f.reduced z)

lemma peak_rate (h : Peak.Both f g (zoom (atTime z t))) (hr : 0 < z.1)
    (ho : (field c z).openTurn (atQ f z t)) :
    0 < peakB f g (atTime z t) ∧
    deriv ((field c z).D 1 ∘ atQ f z) t * (t-0) * peakB f g (atTime z t) =
      -((J:ℝ)*numerator f g (atTime z t)) := by
  let x := zoom (atTime z t)
  have hm : 0 < x.1.m := h.left.good.valid.ready.ratio
  have ht : 0 < x.2 := h.left.good.time
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  have hd : 0 < scaleD c (atTime z t) := pow_pos (mul_pos f.exit.scale hr) _
  refine ⟨mul_pos hd (h.product_pos hr),?_⟩
  have hdq : DifferentiableAt ℝ (atQ f z) t := by
    change DifferentiableAt ℝ (fun u : ℝ => (f.e.E x.1-u^J)/(c*x.1.m)^2) t
    fun_prop
  have hh := (((ho.D_smooth 1).here.differentiableAt (by simp)).comp t hdq).hasDerivAt
  have hb := (f.back (F := (field c z).D 1) (x := x) hm ht hh).deriv
  have hn := h.numerator_eq hr
  rw [Params.D_deriv_factor] at hn
  have he : deriv ((field c (atTime z t)).D 1) (f.top (zoom (atTime z t))) =
      deriv ((field c z).D 1 ∘ atQ f z) t *
        (-t/(J:ℝ)*Shot.factor (J := J) (c := c) (zoom (atTime z t))) := hb
  rw [he] at hn
  rw [_root_.sub_zero,peakB]
  apply mul_right_cancel₀ h.left.factor_pos.ne'
  field_simp at hn
  linear_combination -hn

lemma peak_increasing (h : Peak.Both f g (zoom z)) (hr : 0 < z.1)
    (hn : 0 < numerator f g z) : 0 < deriv ((field c z).D 1) (f.top (zoom z)) := by
  obtain ⟨r,hr',he⟩ := h.numerator_sign hr
  rw [Params.D_deriv_factor] at he
  exact pos_of_mul_pos_right (he.trans_gt (mul_pos hr' hn)) (sq_nonneg _)

lemma peak_regular (f : Shot w c v a J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 → (x.1.actual c).regular (f.top x) := by
  have ht : Tendsto (turnY J) (𝓝 (ref a,0)) (𝓝 (ref a,0)) := by
    simpa [turnY,zero_pow f.power.ne'] using
      (show Continuous (turnY J) by unfold turnY;fun_prop).tendsto (ref a,0)
  filter_upwards [ht.eventually (f.e.regular f.exit.scale)] with x hx hm hy
  exact (hx hm).mpr (pow_pos hy _)

end CrossZero.Realization
