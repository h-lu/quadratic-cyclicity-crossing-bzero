module

public import CrossZero.DistanceMate

@[expose] public section

/-! Heights of corresponding points of the finite chain. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {ι : Type*} {F : Filter ι} {w : ι → Plane} {h D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {x c : ℝ}

variable {P W : ι → PoincareDisc} {e : ι → ℝ}

lemma coord_limit {j : Fin 3} {r : ℝ} (hp : Tendsto (fun i => (P i).val j) F (𝓝 r))
    (he : Tendsto e F (𝓝 0)) (hd : ∀ᶠ i in F, dist (P i) (W i) ≤ e i) :
    Tendsto (fun i => (W i).val j) F (𝓝 r) := by
  have hh := hp.sub he
  have ht := hp.add he
  rw [sub_zero] at hh
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh ht
  · filter_upwards [hd] with i hi
    linarith [(abs_le.mp ((coord_le_dist _ _ j).trans hi)).2]
  filter_upwards [hd] with i hi
  linarith [(abs_le.mp ((coord_le_dist _ _ j).trans hi)).1]

lemma Direction.chain (s : Direction F P h x c) (hc : 0 < c) (he : Tendsto e F (𝓝 0))
    (hd : ∀ᶠ i in F, dist (P i) (W i) ≤ e i) :
    Tendsto (fun i => lat (W i)) F (𝓝 (c/length x c)) ∧
      Tendsto (fun i => alt (W i)) F (𝓝 0) ∧ ∀ᶠ i in F, 0 < lat (W i) := by
  have hv := coord_limit (j := 1) s.vertical he hd
  exact ⟨hv,coord_limit (j := 2) s.zero he hd,
    hv.eventually (lt_mem_nhds (div_pos hc (length_pos x hc)))⟩

lemma Direction.chain_scaled (s : Direction F P h x c) (hc : 0 < c) (hx : 0 ≤ x)
    (he : Tendsto e F (𝓝 0)) (hd : ∀ᶠ i in F, dist (P i) (W i) ≤ e i)
    (hs : Tendsto D F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < D i)
    (hw : ∀ᶠ i in F, W i ∈ CrossZero.chain (D i)) :
    Tendsto (fun i => alt (W i)/Real.sqrt (D i)) F (𝓝 (x/length x c)) := by
  obtain ⟨hl,hz,hu⟩ := s.chain hc he hd
  have ht := (hs.sqrt.mul hl).add (((hs.mul (hl.pow 2)).add
    (((hs.const_mul 2).const_add 1).mul
      (((hl.pow 2).const_sub 1).sub (hz.pow 2)))).sqrt)
  have heq : 1-(c/length x c)^2 = (x/length x c)^2 := by
    rw [div_pow,div_pow,length_sq]
    have hh : 0 < x^2+c^2 := by positivity
    field_simp
    ring
  simp only [Real.sqrt_zero,zero_mul,mul_zero,add_zero,one_mul,zero_add,
    zero_pow (by decide : 2 ≠ 0),sub_zero,heq,Real.sqrt_sq (div_nonneg hx (length_pos x hc).le)] at ht
  apply ht.congr'
  filter_upwards [hp,hw,hu] with i h₁ h₂ h₃
  exact (height_formula h₁ h₂ h₃).symm

end CrossZero.Distance
