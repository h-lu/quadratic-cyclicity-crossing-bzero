module

public import CrossZero.ReturnIdentity

@[expose] public section

/-! Vanishing order in the smooth category, including infinite order.
The reparametrization lemma only uses a nonzero first derivative, so
there is no assumption that a flat root is isolated or non-isolated. -/

noncomputable section
open Filter Set Topology Asymptotics
namespace CrossZero

def zeroOrder (f : ℝ → ℝ) (x : ℝ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = m ∧ iteratedDeriv n f x ≠ 0}

def SmoothNear (f : ℝ → ℝ) (x : ℝ) : Prop := ∀ᶠ t in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f t

def IsolatedZero (f : ℝ → ℝ) (x : ℝ) : Prop := ∀ᶠ t in 𝓝 x, f t = 0 ↔ t = x

variable {f g φ : ℝ → ℝ} {x y : ℝ} {n : ℕ}

lemma le_zeroOrder :
    (n : ℕ∞) ≤ zeroOrder f x ↔ ∀ j < n, iteratedDeriv j f x = 0 := by
  constructor
  · intro h j hj
    by_contra hn
    have hle : zeroOrder f x ≤ (j : ℕ∞) := sInf_le ⟨j,rfl,hn⟩
    exact hj.not_ge (ENat.natCast_le_natCast.mp (h.trans hle))
  · intro h
    apply le_sInf
    rintro _ ⟨j,rfl,hj⟩
    exact ENat.natCast_le_natCast.mpr (le_of_not_gt fun e => hj (h _ e))

lemma zeroOrder_congr (h : f =ᶠ[𝓝 x] g) : zeroOrder f x = zeroOrder g x := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp only [le_zeroOrder,h.iteratedDeriv_eq]

lemma zeroOrder_shift (f : ℝ → ℝ) (x : ℝ) : zeroOrder (fun t => f (x+t)) 0 = zeroOrder f x := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp only [le_zeroOrder,iteratedDeriv_comp_const_add,add_zero]

lemma one_le_zeroOrder : 1 ≤ zeroOrder f x ↔ f x = 0 := by
  simpa using (le_zeroOrder (f := f) (x := x) (n := 1))

lemma zeroOrder_le {m : ℕ} (hn : iteratedDeriv m f x ≠ 0) : zeroOrder f x ≤ (m : ℕ∞) :=
  sInf_le ⟨m,rfl,hn⟩

lemma zeroOrder_deriv (h : f x = 0) : zeroOrder f x = zeroOrder (deriv f) x + 1 := by
  apply ENat.eq_of_forall_natCast_le_iff
  rintro (_|n)
  · simp
  rw [Nat.cast_succ,ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤),le_zeroOrder,
    ← Nat.cast_succ,le_zeroOrder]
  constructor
  · exact fun h₁ j hj => by rw [← iteratedDeriv_succ']; exact h₁ _ (by omega)
  · rintro h₁ (_|j) hj
    · simpa using h
    · rw [iteratedDeriv_succ']
      exact h₁ _ (by omega)

lemma SmoothNear.here (h : SmoothNear f x) : ContDiffAt ℝ (⊤ : ℕ∞) f x := h.self_of_nhds

lemma SmoothNear.shift (h : SmoothNear f x) : SmoothNear (fun t => f (x+t)) 0 := by
  have ht : Tendsto (fun t => x+t) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0:ℝ)))
  filter_upwards [ht.eventually h] with t hs
  exact hs.comp (f := fun u => x+u) t (by fun_prop)

lemma SmoothNear.interval (h : SmoothNear f 0) :
    ∃ δ > 0, ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo (-δ) δ) := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,fun t ht => (he ?_).contDiffWithinAt⟩
  simpa [Real.dist_eq,abs_lt] using ht

lemma SmoothNear.order_iff (h : SmoothNear f 0) (n : ℕ) :
    (↑(n+1) : ℕ∞) ≤ zeroOrder f 0 ↔ f =o[𝓝 0] (fun t => t^n) := by
  obtain ⟨δ,hδ,hc⟩ := h.interval
  rw [le_zeroOrder,← forall_iteratedDeriv_eq_zero_iff_isLittleO hδ hc n]
  simp only [Nat.lt_succ_iff]

lemma SmoothNear.bounds (h : SmoothNear φ 0) (h0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0) :
    map φ (𝓝 0) = 𝓝 0 ∧ (φ =O[𝓝 0] fun t => t) ∧ ((fun t => t) =O[𝓝 0] φ) ∧
      ∀ᶠ t in 𝓝 0, φ t = 0 ↔ t = 0 := by
  obtain ⟨δ,hδ,hc⟩ := h.interval
  obtain ⟨r,hr,c,hc',d,_,hb⟩ := strictDeriv_bilipschitz_bounds hδ hc hd
  have he : ∀ᶠ t in 𝓝 0, c * |t| ≤ |φ t| ∧ |φ t| ≤ d * |t| := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
    simpa [h0] using hb t ht 0 (Metric.mem_ball_self hr)
  refine ⟨?_,isBigO_iff.mpr ⟨d,he.mono fun t ht => by simpa using ht.2⟩,
    isBigO_iff.mpr ⟨c⁻¹,?_⟩,?_⟩
  · have hs : HasStrictDerivAt φ (deriv φ 0) 0 := h.here.hasStrictDerivAt
      (h.here.differentiableAt (by simp)).hasDerivAt (by simp)
    rw [hs.map_nhds_eq hd,h0]
  · filter_upwards [he] with t ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs,le_inv_mul_iff₀ hc']
    exact ht.1
  · filter_upwards [he] with t ht
    refine ⟨fun hφ => ?_,fun e => e.symm ▸ h0⟩
    have hle := ht.1
    rw [hφ,abs_zero] at hle
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc') (abs_nonneg _))

/-- A local change of input with nonzero derivative preserves all jet orders. -/
theorem zeroOrder_reparam (hf : SmoothNear f 0) (hg : SmoothNear g 0)
    (hφ : SmoothNear φ 0) (h0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0)
    (he : f =ᶠ[𝓝 0] g ∘ φ) : zeroOrder f 0 = zeroOrder g 0 := by
  obtain ⟨hm,h₁,h₂,_⟩ := hφ.bounds h0 hd
  apply ENat.eq_of_forall_natCast_le_iff
  rintro (_|n)
  · simp
  rw [hf.order_iff n,hg.order_iff n]
  have hmap : (g =o[map φ (𝓝 0)] (fun t => t^n)) ↔
      ((g ∘ φ) =o[𝓝 0] (fun t => (φ t)^n)) := isLittleO_map
  rw [hm] at hmap
  exact ⟨fun h => hmap.mpr ((h.congr' he .rfl).trans_isBigO (h₂.pow n)),
    fun h => ((hmap.mp h).trans_isBigO (h₁.pow n)).congr' he.symm .rfl⟩

end CrossZero
