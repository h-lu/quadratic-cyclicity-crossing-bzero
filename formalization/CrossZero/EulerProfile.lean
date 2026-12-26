module

public import CrossZero.ProfileIFT

@[expose] public section

/-! A regular solution of a scalar Briot–Bouquet equation with a varying parameter. -/
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval ContDiff
namespace CrossZero.Saddle

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {n : ℕ} {p : P}

omit [NormedSpace ℝ P] [CompleteSpace P] in
lemma uniform_scale {A : (P × ℝ) × C(I,ℝ) → Prop}
    (h : ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:C(I,ℝ))), A x) :
    ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:C(I,ℝ))), ∀ t : I,
      A ((x.1.1,x.1.2*(t:ℝ)),scale t x.2) := by
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [ball_mem_nhds _ hr] with x hx t
  apply hs
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right,
    max_lt_iff, max_lt_iff] at hx
  rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff, max_lt_iff]
  refine ⟨⟨hx.1.1, ?_⟩, (norm_scale _ _).trans_lt hx.2⟩
  rw [norm_mul, Real.norm_eq_abs (t:ℝ), abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) t.property.2).trans_lt hx.1.2

theorem profile (hn : 1 ≤ n) {f : P × ℝ × ℝ → ℝ}
    (hf : ContDiffAt ℝ n f (p,0,0)) (h0 : f (p,0,0) = 0)
    (hd : HasDerivAt (fun z => f (p,0,z)) 0 0)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ m : P × ℝ → ℝ, m (p,0) = 0 ∧ ContDiffAt ℝ n m (p,0) ∧
      (∀ᶠ x in 𝓝 (p,(0:ℝ)), (∀ t : I, f (x.1,x.2*(t:ℝ),0) = 0) → m x = 0) ∧
      ∀ᶠ x in 𝓝 (p,(0:ℝ)), (a+1)*m x + x.2 * deriv (fun w => m (x.1,w)) x.2 =
        f (x.1,x.2,m x) := by
  obtain ⟨hc, he, hD, hv⟩ := super_props hn hf h0 hd
  let A := average a ha
  let F := A ∘ super f
  have hF : ContDiffAt ℝ n F ((p,0),0) := A.contDiff.contDiffAt.comp _ hc
  have hF0 : F ((p,0),0) = 0 := by simp [F, he]
  have hFD : HasFDerivAt (𝕜 := ℝ) (fun z => F ((p,0),z)) 0 0 := by
    simpa [F, Function.comp_def] using! A.hasFDerivAt.comp _ hD
  obtain ⟨S, hS, hSc, hq⟩ := fixedLocal hn hF hF0 hFD
  let m : P × ℝ → ℝ := (evalCLM (1:I)) ∘ S
  have hm : ContDiffAt ℝ n m (p,0) := (evalCLM (1:I)).contDiff.contDiffAt.comp _ hSc
  refine ⟨m, by simp [m, hS], hm, ?_, ?_⟩
  · have ht0 : Tendsto (fun x => (x,(0:C(I,ℝ)))) (𝓝 (p,(0:ℝ))) (𝓝 ((p,0),0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht0.eventually (hq.and hv)] with x hx hz
    have heq : super f (x,0) = 0 :=
      ContinuousMap.ext fun t => (hx.2 t).trans (hz t)
    have hx' : S x = 0 := hx.1.mp (by change A (super f (x,0)) = 0; rw [heq, map_zero])
    simp [m,hx']
  have ht : Tendsto (fun x => (x, S x)) (𝓝 (p,0)) (𝓝 ((p,0),0)) :=
    tendsto_id.prodMk_nhds (show Tendsto S _ (𝓝 0) by rw [← hS]; exact hSc.continuousAt)
  filter_upwards [ht.eventually (hq.and hv), ht.eventually (uniform_scale (hq.and hv)),
      hm.eventually (by simp)] with x hx hu hmx
  have hs : A (super f (x,S x)) = S x := hx.1.mpr rfl
  have hb (t : I) : m (x.1,x.2 * (t:ℝ)) = average a ha (super f (x,S x)) t := by
    have hscale : super f ((x.1,x.2*(t:ℝ)), scale t (S x)) = scale t (super f (x,S x)) := by
      apply ContinuousMap.ext
      intro s
      rw [(hu t).2 s]
      change f (x.1,x.2*(t:ℝ)*(s:ℝ), S x (s*t)) = super f (x,S x) (s*t)
      rw [hx.2 (s*t)]
      change f (x.1,x.2*(t:ℝ)*(s:ℝ), S x (s*t)) =
        f (x.1,x.2*((s:ℝ)*(t:ℝ)),S x (s*t))
      rw [mul_assoc, mul_comm (t:ℝ)]
    have hst : S (x.1,x.2*(t:ℝ)) = scale t (S x) := (hu t).1.mp (by
      change average a ha (super f ((x.1,x.2*(t:ℝ)),scale t (S x))) = _
      rw [hscale, average_scale, show average a ha (super f (x,S x)) = S x from hs])
    change S (x.1,x.2*(t:ℝ)) 1 = A (super f (x,S x)) t
    rw [hst, hs]
    change S x (1*t) = S x t
    rw [one_mul]
  have hn' : (1:ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hdx : DifferentiableAt ℝ (fun w => m (x.1,w)) x.2 :=
    (hmx.differentiableAt (zero_lt_one.trans_le hn').ne').comp _
      (f := fun w => (x.1,w)) (by fun_prop)
  have hy : HasDerivAt (fun t : ℝ => m (x.1,x.2*t))
      (deriv (fun w => m (x.1,w)) x.2 * x.2) 1 := by
    have h' : HasDerivAt (fun w => m (x.1,w))
        (deriv (fun w => m (x.1,w)) x.2) (x.2*1) := by rw [mul_one]; exact hdx.hasDerivAt
    simpa [Function.comp_def] using h'.comp 1 ((hasDerivAt_id' (1:ℝ)).const_mul x.2)
  have heq := average_derivative ha _ hy hb
  rw [hx.2 1] at heq
  simpa [mul_comm _ x.2, m] using heq

end CrossZero.Saddle
