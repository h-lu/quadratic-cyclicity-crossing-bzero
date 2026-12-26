module

public import CrossZero.DistanceSmall

@[expose] public section

/-! The unit lower bound in the chain metric. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

lemma summit_estimate {d h a Q e : ℝ} {P : PoincareDisc} (hd : 0 < d) (hq : 0 < Q)
    (hy : 0 < lat (mate d P)) (he : e/d ≤ a) (ht : dist P (mate d P) ≤ e) :
    (2*lat (mate d P)-a)*(h^2*Q) ≤ (h/Real.sqrt d)^2 * (alt P*Q) := by
  have hu := upper_height hd (mate_mem d P) hy
  have hv : |alt P-alt (mate d P)| ≤ e := (coord_le_dist _ _ 2).trans ht
  have hw : (2*lat (mate d P)-a)*d ≤ alt P := by
    linarith [(abs_le.mp hv).1,(div_le_iff₀ hd).mp he]
  rw [div_pow,Real.sq_sqrt hd.le]
  calc
    _ = h^2/d * ((2*lat (mate d P)-a)*d*Q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hq.le) (by positivity)

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}

lemma contradiction_ratio [F.NeBot] {a x : ℝ} (s : Family F D Y Γ) (ha : a < 1)
    (hx : x ∈ Icc (0:ℝ) 1)
    (he : ∀ᶠ i in F, setDist (D i) (Γ i)/D i ≤ a)
    (ht : Tendsto (fun i => size (Y i)/Real.sqrt (D i)) F (𝓝 x)) : False := by
  let ε := (1-a)/(2*(2-a))
  have hp : 0 < 2-a := by linarith
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hε' : ε ≤ 1 := by unfold ε; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hl,hv,hd⟩ := s.summit_info
  have h := (hv.const_mul 2).sub_const a
  rw [mul_one] at h
  have hn := le_of_tendsto_of_tendsto (h.mul_const (1-ε)) ((ht.pow 2).mul hl) (by
    filter_upwards [he,s.positive,s.tall.eventually (eventually_gt_atTop 0),hd,
      s.scaled_lower hε hε',hv.eventually (lt_mem_nhds zero_lt_one),
      h.eventually (lt_mem_nhds hp)] with i hi hi' hq hu hs hy hv'
    exact (mul_le_mul_of_nonneg_left hs.le hv'.le).trans (summit_estimate hi' hq hy hi hu))
  have heq : (2-a)*ε = (1-a)/2 := by unfold ε; field_simp
  nlinarith [hx.1,hx.2]

theorem Family.metric_lower (s : Family F D Y Γ) :
    Lower F (fun i => setDist (D i) (Γ i)/D i) 1 := by
  intro a ha
  apply by_ultra
  intro U hU
  by_contra h
  have he : ∀ᶠ i in (U : Filter ι), setDist (D i) (Γ i)/D i ≤ a := by
    simpa only [not_lt] using (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h))
  have su := s.restrict hU
  obtain ⟨x,hx,h⟩ := compact_limit su one_pos
  exact contradiction_ratio su ha hx he (su.side_ratio one_pos hx.1 h he)

end CrossZero.Distance
