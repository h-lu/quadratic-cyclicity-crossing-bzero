module

public import CrossZero.ReflectedLimit

@[expose] public section

/-! A uniform logarithmic balance for two positive gaps. All estimates
below allow their ratio to tend to zero or infinity. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Saddle

def logMean (u v : ℝ) := if u = v then u else (u-v)/(log u-log v)

lemma logMean_mem_aux {u v : ℝ} (hu : 0 < u) (hv : u < v) : logMean u v ∈ Icc u v := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope Real.log (fun x => x⁻¹) hv
    (fun x hx => (Real.hasDerivAt_log (hu.trans_le hx.1).ne').continuousAt.continuousWithinAt)
    (fun x hx => Real.hasDerivAt_log (hu.trans hx.1).ne')
  rw [logMean,ite_eq_right hv.ne,← neg_div_neg_eq,neg_sub,neg_sub,← inv_div,← he,inv_inv]
  exact Ioo_subset_Icc_self hc

lemma logMean_mem {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    logMean u v ∈ Icc (min u v) (max u v) := by
  rcases lt_trichotomy u v with h|h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact logMean_mem_aux hu h
  · subst v; simp [logMean]
  rw [min_eq_right h.le,max_eq_left h.le,show logMean u v = logMean v u by
    rw [logMean,logMean,ite_eq_right h.ne,ite_eq_right h.ne',← neg_div_neg_eq,neg_sub,neg_sub]]
  exact logMean_mem_aux hv h

lemma logMean_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    logMean u v * (log u-log v) = u-v := by
  by_cases he : u = v
  · simp [he]
  rw [logMean,ite_eq_right he,div_mul_cancel₀]
  exact sub_ne_zero.mpr (fun h => he (Real.log_injOn_pos hu hv h))

def nearRate (u v a b : ℝ) := if u ≤ v then a else b

lemma log_balance {u v a b j : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : a*log u-b*log v+j=0) (r : ℝ) :
    nearRate u v a b * ((u-v)/r) + logMean u v * log (max u v) * ((a-b)/r) +
      logMean u v * (j/r) = 0 := by
  have hh := logMean_eq hu hv
  rw [nearRate]
  split
  · next h =>
      rw [max_eq_right h]
      linear_combination (logMean u v/r)*he - (a/r)*hh
  · next h =>
      rw [max_eq_left (le_of_not_ge h)]
      linear_combination (logMean u v/r)*he - (b/r)*hh

lemma rate_balance {u v : ℝ} (a b : ℝ) (hu : 0 < u) (hv : 0 < v) :
    u*v*(b/v-a/u) = nearRate u v a b * (u-v)-min u v*(a-b) := by
  rw [nearRate]
  split
  · next h => rw [min_eq_left h]; field_simp; ring
  · next h => rw [min_eq_right (le_of_not_ge h)]; field_simp; ring

def normalizedSlope (u v n k k' : ℝ) := n + (log (max u v))⁻¹ * k +
  (log (max u v))⁻¹ * (min u v/logMean u v) * (n-max u v*k')

lemma slope_balance {u v a b j j' r : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : a*log u-b*log v+j=0) (hL : log (max u v) < 0) (hr : r ≠ 0) :
    u*v*(b/v-a/u+j')/r = logMean u v * (-log (max u v)) *
      normalizedSlope u v ((a-b)/r) (j/r) (j'/r) := by
  have hξ := (lt_min hu hv).trans_le (logMean_mem hu hv).1
  have hM : min u v * max u v = u*v := min_mul_max u v
  have h1 := log_balance hu hv he r
  rw [mul_add,rate_balance a b hu hv,normalizedSlope]
  have h2 : nearRate u v a b * ((u-v)/r) =
      -(logMean u v * log (max u v) * ((a-b)/r)) - logMean u v * (j/r) := by linarith
  rw [add_div,sub_div,mul_div_assoc,h2]
  conv_lhs => rhs; rw [← hM]
  field_simp [hξ.ne',hL.ne]
  ring

variable {ι : Type} {L : Filter ι} {u v a b : ι → ℝ}

lemma nearRate_lim {c : ℝ} (u v : ι → ℝ) (ha : Tendsto a L (𝓝 c)) (hb : Tendsto b L (𝓝 c)) :
    Tendsto (fun i => nearRate (u i) (v i) (a i) (b i)) L (𝓝 c) := by
  apply tendsto_def.mpr
  intro s hs
  filter_upwards [ha hs,hb hs] with i h1 h2
  change nearRate (u i) (v i) (a i) (b i) ∈ s
  unfold nearRate
  split <;> assumption

lemma mean_lim (hu : Tendsto u L (𝓝 0)) (hv : Tendsto v L (𝓝 0))
    (hp : ∀ i, 0 < u i) (hq : ∀ i, 0 < v i) :
    Tendsto (fun i => logMean (u i) (v i)) L (𝓝 0) ∧
    Tendsto (fun i => logMean (u i) (v i) * log (max (u i) (v i))) L (𝓝 0) ∧
    Tendsto (fun i => (log (max (u i) (v i)))⁻¹) L (𝓝 0) ∧
    Tendsto (fun i => (log (max (u i) (v i)))⁻¹ *
      (min (u i) (v i)/logMean (u i) (v i))) L (𝓝 0) := by
  have hM := hu.max hv
  rw [max_self] at hM
  have hM' (i) : 0 < max (u i) (v i) := lt_max_of_lt_left (hp i)
  have hln := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hM,Eventually.of_forall hM'⟩)
  have hneg : ∀ᶠ i in L, log (max (u i) (v i)) < 0 := hln.eventually (eventually_lt_atBot 0)
  have hL := tendsto_inv_atBot_zero.comp hln
  have hx (i) := logMean_mem (hp i) (hq i)
  have hmin (i) := lt_min (hp i) (hq i)
  have ht (i) := (hmin i).trans_le (hx i).1
  have hml := Real.continuous_mul_log.continuousAt.tendsto.comp hM
  simp only [zero_mul] at hml
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM
    (fun i => (ht i).le) (fun i => (hx i).2),?_,hL,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hml tendsto_const_nhds
    · filter_upwards [hneg] with i hi
      exact mul_le_mul_of_nonpos_right (hx i).2 hi.le
    filter_upwards [hneg] with i hi
    exact mul_nonpos_of_nonneg_of_nonpos (ht i).le hi.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
  · filter_upwards [hneg] with i hi
    simpa only [mul_one] using! mul_le_mul_of_nonpos_left ((div_le_one (ht i)).mpr (hx i).1)
      (inv_nonpos.mpr hi.le)
  filter_upwards [hneg] with i hi
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hi.le) (div_nonneg (hmin i).le (ht i).le)

lemma slope_lim {n k k' : ι → ℝ} {n₀ k₀ k₀' : ℝ}
    (hu : Tendsto u L (𝓝 0)) (hv : Tendsto v L (𝓝 0))
    (hp : ∀ i, 0 < u i) (hq : ∀ i, 0 < v i)
    (hn : Tendsto n L (𝓝 n₀)) (hk : Tendsto k L (𝓝 k₀)) (hk' : Tendsto k' L (𝓝 k₀')) :
    Tendsto (fun i => normalizedSlope (u i) (v i) (n i) (k i) (k' i)) L (𝓝 n₀) := by
  obtain ⟨_,_,h1,h2⟩ := mean_lim hu hv hp hq
  simpa only [zero_mul,add_zero] using! (hn.add (h1.mul hk)).add
    (h2.mul (hn.sub ((hu.max hv).mul hk')))

theorem balance_limit [L.NeBot] {r j j' β : ι → ℝ} {c Y N K K' B : ℝ}
    (hu : Tendsto u L (𝓝 0)) (hv : Tendsto v L (𝓝 0))
    (hp : ∀ i, 0 < u i) (hq : ∀ i, 0 < v i)
    (ha : Tendsto a L (𝓝 c)) (hb : Tendsto b L (𝓝 c)) (hc : 0 < c)
    (hr : ∀ i, 0 < r i)
    (hY : Tendsto (fun i => (u i-v i)/r i) L (𝓝 Y))
    (hN : Tendsto (fun i => (a i-b i)/r i) L (𝓝 N))
    (hK : Tendsto (fun i => j i/r i) L (𝓝 K))
    (hK' : Tendsto (fun i => j' i/r i) L (𝓝 K'))
    (hB : Tendsto β L (𝓝 B))
    (hz : ∀ᶠ i in L, a i*log (u i)-b i*log (v i)+j i = 0)
    (hs : ∀ᶠ i in L, 0 ≤ β i * (b i/v i-a i/u i+j' i)) :
    Y = 0 ∧ 0 ≤ B * N := by
  obtain ⟨hξ,hL,_⟩ := mean_lim hu hv hp hq
  constructor
  · have ht := (((nearRate_lim u v ha hb).mul hY).add (hL.mul hN)).add (hξ.mul hK)
    simp only [zero_mul,add_zero] at ht
    have e : c*Y = 0 := by
      apply tendsto_nhds_unique ht
      apply (tendsto_const_nhds (x := (0:ℝ))).congr'
      filter_upwards [hz] with i hi
      exact (log_balance (hp i) (hq i) hi (r i)).symm
    exact (mul_eq_zero.mp e).resolve_left hc.ne'
  apply ge_of_tendsto (hB.mul (slope_lim hu hv hp hq hN hK hK'))
  have hM := hu.max hv
  rw [max_self] at hM
  filter_upwards [hz,hs,hM.eventually_lt_const zero_lt_one] with i hi hsi hmi
  have hlog := Real.log_neg (lt_max_of_lt_left (hp i)) hmi
  have hpos := (lt_min (hp i) (hq i)).trans_le (logMean_mem (hp i) (hq i)).1
  rw [← mul_nonneg_iff_of_pos_left (mul_pos hpos (neg_pos.mpr hlog)),mul_left_comm,
    ← slope_balance (j' := j' i) (hp i) (hq i) hi hlog (hr i).ne',← mul_div_assoc,
    mul_left_comm]
  exact div_nonneg (mul_nonneg (mul_pos (hp i) (hq i)).le hsi) (hr i).le

end CrossZero.Saddle
