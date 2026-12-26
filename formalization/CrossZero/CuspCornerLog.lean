module

public import CrossZero.CuspAttenuation

@[expose] public section

/-! Variation of the whole upper logarithmic ratio in the corner,
weighted by the positive distance to the signed moving saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

def cornerUnit (h : Pair W c v) (x : Foot) :=
  Real.log (h.V x) - Real.log (h.U (h.launch x))

def cornerU (h : Pair W c v) (x : Foot) :=
  Real.log (distanceTo h x) - attenuation h x + cornerUnit h x

lemma cornerUnit_c (h : Pair W c v) : ContDiffAt ℝ 1 (cornerUnit h) tip := by
  have he := h.eval_c (by norm_num) h.U_c
  exact ((h.V_c.of_le (by norm_num)).log (h.V0.trans_ne one_ne_zero)).sub
    ((he.of_le (by norm_num)).log (by rw [h.launch0];exact h.U0.ne'))

lemma cornerU_eq (h : Pair W c v) : ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 →
    cornerU h x = Real.log (h.lrate x)-Real.log (h.rrate x) := by
  filter_upwards [h.d.positive,h.V_c.continuousAt.eventually (lt_mem_nhds (h.V0.trans_gt one_pos)),
    h.launch_t.eventually (h.U_c.continuousAt.eventually (lt_mem_nhds h.U0))]
    with x hp hv hu hx
  have ht := sub_pos.mpr (max_lt_iff.mp hx).2
  rw [Pair.lrate,Pair.rrate,Real.log_mul ht.ne' hv.ne',Real.log_mul (hp hx).ne' hu.ne']
  unfold cornerU cornerUnit distanceTo attenuation
  ring

lemma cornerU_slope (h : Pair W c v) :
    ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 → ∀ θ, HasDerivAt (cornerU h ∘ slide x θ)
      (paramD (distanceTo h) θ x/distanceTo h x -
        paramD (attenuation h) θ x + paramD (cornerUnit h) θ x) 0 := by
  filter_upwards [h.d.positive,(distance_c h).eventually (by simp),
    (cornerUnit_c h).eventually (by simp)] with x hp hd hc he θ
  have ht : 0 < distanceTo h x := sub_pos.mpr (max_lt_iff.mp he).2
  have huv := partial_law (hd.differentiableAt one_ne_zero) θ
  have hh : (distanceTo h ∘ slide x θ) 0 = distanceTo h x := by simp
  have hl := huv.log (hh.trans_ne ht.ne')
  rw [hh] at hl
  exact (hl.sub (partial_law ((attenuation_c h (hp he)).differentiableAt (by norm_num)) θ)).add
    (partial_law (hc.differentiableAt one_ne_zero) θ)

lemma weighted_slope (h : Pair W c v) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝 ((0:ℝ),tip), h.e.edge u.2.1 < u.2.2 →
      |distanceTo h u.2 * deriv (cornerU h ∘ slide u.2 u.1) 0| ≤ C := by
  obtain ⟨D,hD,hd⟩ := attenuation_bound h
  have ht : ContinuousAt (fun u : ℝ × Foot => paramD (distanceTo h) u.1 u.2 +
      distanceTo h u.2 * paramD (cornerUnit h) u.1 u.2) (0,tip) :=
    (partial_c (distance_c h)).add (((distance_c h).continuousAt.comp
      (x := ((0:ℝ),tip)) (f := Prod.snd) continuousAt_snd).mul (partial_c (cornerUnit_c h)))
  obtain ⟨A,hA,ha⟩ := bounded_near ht
  refine ⟨A+D,add_pos hA hD,?_⟩
  filter_upwards [hd,ha,continuousAt_snd.eventually (cornerU_slope h)] with u hu hv hs he
  have hp : 0 < distanceTo h u.2 := sub_pos.mpr (max_lt_iff.mp he).2
  rw [(hs he u.1).deriv,mul_add,mul_sub,mul_div_cancel₀ _ hp.ne',sub_add_eq_add_sub]
  exact (abs_sub _ _).trans (add_le_add hv (hu he))

end CrossZero.Cusp
