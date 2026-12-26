module

public import CrossZero.ReferenceReturn

@[expose] public section

/-! Vertical width of a reversible energy level and the direction
of travel before the first bottom hit. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

def width (S e r : ℝ) := √(2*(e-V S r))

variable {S Q e r T σ : ℝ} {γ : ℝ → Plane}

lemma width_nonneg (S e r : ℝ) : 0 ≤ width S e r := sqrt_nonneg _

lemma width_zero (h : e ≤ V S r) : width S e r = 0 :=
  sqrt_eq_zero_of_nonpos (by linarith)

lemma width_pos : 0 < width S e r ↔ V S r < e := by
  rw [width,sqrt_pos]
  constructor <;> intro <;> linarith

lemma width_mono (S r : ℝ) : Monotone (fun e => width S e r) :=
  fun a b hab => Real.sqrt_le_sqrt (by linarith)

lemma width_continuous {r : ℝ} (hr : 0 < r) (S e : ℝ) : ContinuousAt (width S e) r :=
  (continuousAt_const.mul (continuousAt_const.sub (V_deriv S hr).continuousAt)).sqrt

lemma level_width {z : Plane} (hz : z ∈ level S Q) : width S (V S Q) (q z) = |z.1| := by
  have he : z.1^2/2 + V S (q z) = V S Q := hz.2
  rw [width,show 2 * (V S Q - V S (q z)) = z.1^2 by linarith,Real.sqrt_sq_eq_abs]

lemma below_antitone (hS : 1 < S) : StrictAntiOn (V S) (Ioc 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun r hr => (V_deriv S hr.1).continuousAt.continuousWithinAt
  · intro r hr
    have hr' : r ∈ Ioc (0:ℝ) (1/2) := interior_subset hr
    rw [(V_deriv S hr'.1).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (low_force hS hr'.2)) hr'.1

lemma before_bottom (hQ : 64 ≤ Q) (hu : Q < S) (hσ : σ^2 = 1) (ht : 0 < T)
    (hd : Segment (σ • (ref S).field) γ T) (hz : γ 0 = upperTurn 0 Q)
    (hn : ∀ t ∈ Ioo 0 T, ¬Bottom (γ t)) :
    ∀ t ∈ Icc 0 T, σ * (γ t).1 ≤ 0 := by
  let f := fun t => σ * (γ t).1
  have hf (t) (h : t ∈ Icc 0 T) : HasDerivAt f (force S (q (γ t))) t := by
    have hx := (deriv_x (hd t h)).const_mul σ
    rw [QuadField.eval_smul,ref_eval] at hx
    simpa only [f,Prod.smul_fst,smul_eq_mul,← mul_assoc,← sq,hσ,one_mul] using hx
  have hf₀ : f 0 = 0 := by simp [f,hz,upperTurn]
  have h₀ : force S (q (γ 0)) < 0 := by
    rw [hz,q_upperTurn]
    exact high_force (by linarith) hu
  intro t h
  change f t ≤ 0
  by_contra! hp
  have h' := h.1.lt_of_ne (by rintro rfl; linarith)
  obtain ⟨s,hs,hs'⟩ := ((Chords.signs_of_deriv_neg (hf 0 (left_mem_Icc.mpr ht.le)) h₀).2.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT h'))).exists
  obtain ⟨u,hu',he,hg,_⟩ := first_up hs'.2 (hs.trans_eq hf₀) hp
    (fun r hr => hf r ⟨hs'.1.le.trans hr.1,hr.2.trans h.2⟩)
  have hu₀ : u ∈ Ioo 0 T := ⟨hs'.1.trans hu'.1,hu'.2.trans_le h.2⟩
  have hne : σ ≠ 0 := by intro he'; rw [he'] at hσ; norm_num at hσ
  have hx : (γ u).1 = 0 := (mul_eq_zero.mp he).resolve_left hne
  have hl : 1/2 ≤ q (γ u) := le_of_not_gt fun hl => hn u hu₀ ⟨hx,hl⟩
  have hK := level_traps hQ hu hd hz u (Ioo_subset_Icc_self hu₀)
  have hh : 4 < q (γ u) := by
    by_contra! h'
    have := level_wide hQ hu hK hl h'
    rw [hx,abs_zero] at this
    linarith
  exact (high_force (show 2 < q (γ u) by linarith) (level_strict hQ hu hK).2).not_ge hg

theorem signed_width (hQ : 64 ≤ Q) (hu : Q < S) (hσ : σ^2 = 1) (ht : 0 < T)
    (hd : Segment (σ • (ref S).field) γ T) (hz : γ 0 = upperTurn 0 Q)
    (hn : ∀ t ∈ Ioo 0 T, ¬Bottom (γ t)) (t) (hs : t ∈ Icc 0 T) :
    σ * (γ t).1 + width S (V S Q) (q (γ t)) = 0 := by
  have h := before_bottom hQ hu hσ ht hd hz hn t hs
  have h₁ : |σ| = 1 := by simpa [hσ] using (Real.sqrt_sq_eq_abs σ).symm
  rw [level_width (level_traps hQ hu hd hz t hs)]
  have he := abs_of_nonpos h
  rw [abs_mul,h₁,one_mul] at he
  linarith

end CrossZero.Melnikov
