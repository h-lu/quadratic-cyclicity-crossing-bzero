module

public import CrossZero.Projection

@[expose] public section

/-! Transfer from a neighbourhood of each point of the normalized
parameter line to the full twelve-dimensional coefficient space.
Only the forward action of the near-identity affine maps is needed. -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero

abbrev Aff := AffineEquiv ℝ Plane Plane

def base (B : ℝ) : Params := (B,0,0,0,0)

@[simp] lemma base_zero : base 0 = 0 := rfl
@[simp] lemma base_field (B : ℝ) : (base B).field = X_B B := Y_zero _
lemma base_continuous : Continuous base := by unfold base; fun_prop

def ChartNormData.params {X : QuadField} (w : ChartNormData X) : Params :=
  ((w.p+1)/2,w.k,w.α,w.b,w.δ)

lemma ChartNormData.equality {X : QuadField} (w : ChartNormData X) :
    X.pushforward w.A (Real.sqrt w.c₀)⁻¹ = w.params.field := by
  rw [w.pushforward_eq]
  change chartField _ _ _ _ _ = chartField (2 * ((w.p+1)/2) - 1) _ _ _ _
  rw [show 2*((w.p+1)/2)-1 = w.p by ring]
  rfl

lemma charts {B : ℝ} (hB : B < 1) :
    ∃ (p : QuadField → Params) (A : QuadField → Aff) (c : QuadField → ℝ),
      Tendsto p (𝓝 (X_B B)) (𝓝 (base B)) ∧
      (∀ᶠ X in 𝓝 (X_B B), 0 < c X ∧ X.pushforward (A X) (c X) = (p X).field) ∧
      ∀ ε > 0, ∀ᶠ X in 𝓝 (X_B B), ∀ u : PoincareDisc, dist (poincareAction (A X) u) u < ε := by
  classical
  obtain ⟨η,hη,C,_,h⟩ := exists_chart_normalization hB
  let D (X : QuadField) := C * ‖X - X_B B‖
  have hall (X : QuadField) : ∃ (p : Params) (A : Aff) (c : ℝ), ‖X - X_B B‖ < η →
      (0 < c ∧ X.pushforward A c = p.field) ∧
      ‖p - base B‖ ≤ D X ∧ ‖A (0,0)‖ ≤ D X ∧
      ‖A.linear (1,0) - (1,0)‖ ≤ D X ∧ ‖A.linear (0,1) - (0,1)‖ ≤ D X := by
    by_cases hx : ‖X - X_B B‖ < η
    · obtain ⟨w,hp,hk,ha,hb,hd,h₀,h₁,h₂,_⟩ := h X hx
      refine ⟨w.params,w.A,_,fun _ => ⟨⟨inv_pos.mpr (Real.sqrt_pos.mpr w.hc₀),w.equality⟩,
        ?_,h₀,h₁,h₂⟩⟩
      simp only [ChartNormData.params,base,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
        sub_zero,Real.norm_eq_abs,max_le_iff]
      refine ⟨?_,hk,ha,hb,hd⟩
      unfold D
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,abs_nonneg (w.p-(2*B-1))]
    exact ⟨0,AffineEquiv.refl ℝ Plane,0,fun h' => False.elim (hx h')⟩
  choose p A c hw using hall
  have he := (show ∀ᶠ X in 𝓝 (X_B B), ‖X - X_B B‖ < η from by
    simpa only [mem_ball,dist_eq_norm] using (eventually_mem_set.mpr (ball_mem_nhds (X_B B) hη)
      : ∀ᶠ X in 𝓝 (X_B B), dist X (X_B B) < η)).mono hw
  have hD : Tendsto D (𝓝 (X_B B)) (𝓝 0) := by
    have ht : Continuous D := by unfold D; fun_prop
    simpa [D] using ht.tendsto (X_B B)
  have squeeze {E : Type} [NormedAddCommGroup E] {f : QuadField → E} {x : E}
      (hf : ∀ᶠ X in 𝓝 (X_B B), ‖f X - x‖ ≤ D X) : Tendsto f (𝓝 (X_B B)) (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) hf hD)
  refine ⟨p,A,c,squeeze (he.mono fun _ hp => hp.2.1),he.mono fun _ hp => hp.1,
    tendsto_poincareAction_uniform ?_ ?_ ?_⟩
  · apply squeeze
    filter_upwards [he] with X hx
    change ‖A X (0,0) - 0‖ ≤ _
    rw [sub_zero]
    exact hx.2.2.1
  · exact squeeze (he.mono fun _ hp => hp.2.2.2.1)
  · exact squeeze (he.mono fun _ hp => hp.2.2.2.2)

end CrossZero
