module

public import CrossZero.PositiveRectangle

@[expose] public section

/-! The reference ovals approach every direction of the equator.
The threshold may depend on the fixed positive base. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

variable {t S Q R X Y ε : ℝ} {z : Plane}

lemma ray_hit (h : small t) (hq : Large t Q) (hu : Q < S)
    (hR : 2 ≤ R) (hb : Below t S Q R)
    (he : X^2+Y^2=1) (hy : 0 ≤ Y) :
    ∃ L : ℝ, R/2 ≤ L ∧ (L*X,L*Y) ∈ level (data t S) Q := by
  let f := fun u : ℝ => (u*X,u*Y)
  have hs := hq.mono hu.le
  have h₀ := hs.one h
  have hl := floor_lt h hs
  have h₁ : 1/R ≤ 1 := (div_le_iff₀ (by linarith : 0 < R)).mpr (by linarith)
  have hstart : E (data t S) (f 0) < pot t S Q :=
    hb _ (by simp [f]; linarith) (by simp [f,q]; exact ⟨by simpa using h₁,by linarith⟩)
  have htop : ∃ U ≥ 0, q (f U) ≤ S ∧ pot t S Q ≤ E (data t S) (f U) := by
    rcases hy.eq_or_lt with hy'|hy'
    · subst Y
      let U := √(2*pot t S Q)
      have hsq : U^2 = 2*pot t S Q :=
        Real.sq_sqrt (mul_pos (by norm_num) (pot_pos h h₀ (hq.pos h) hu.le)).le
      have hz : q (f U) = 1 := by simp [f,q]
      refine ⟨U,sqrt_nonneg _,hz.trans_le h₀.le,?_⟩
      have hx : X^2 = 1 := by simpa using he
      rw [E,hz,show W (data t S) 1 = 1 from Z_one t,
        show (f U).1 = U*X from rfl,mul_pow,hx,hsq]
      have hv : 0 < V (data t S) 1 := pot_pos h h₀ one_pos h₀.le
      linarith
    let U := (S-1)/Y
    have hz : q (f U) = S := by
      simp only [f,q,U,div_mul_cancel₀ _ hy'.ne']
      ring
    refine ⟨U,div_nonneg (sub_nonneg.mpr h₀.le) hy, hz.le,?_⟩
    refine le_trans ?_ (E_ge t S (by rw [hz]; exact hs.pos h))
    rw [hz]
    exact (sub_pos.mp (gap_pos h hs (by linarith [hq.high h]) hu)).le
  obtain ⟨U,hU,hz,hend⟩ := htop
  have hpos (u) (hu : 0 ≤ u) : 1 ≤ q (f u) := le_add_of_nonneg_right (mul_nonneg hu hy)
  have hc : ContinuousOn (E (data t S) ∘ f) (Icc 0 U) := by
    intro r hr
    exact ((E_cont t S (zero_lt_one.trans_le (hpos r hr.1))).comp
      (show ContinuousAt f r by unfold f; fun_prop)).continuousWithinAt
  obtain ⟨L,hL,he'⟩ := intermediate_value_Icc hU hc (show pot t S Q ∈ Icc _ _ from
    ⟨hstart.le,hend⟩)
  change E (data t S) (f L) = pot t S Q at he'
  have hq' := hpos L hL.1
  have hu' : q (f L) ≤ S := (add_le_add_right (mul_le_mul_of_nonneg_right hL.2 hy) 1).trans hz
  refine ⟨L,?_,⟨show q (f L) ∈ Icc (floorQ t S) S from ⟨by linarith,hu'⟩,he'⟩⟩
  by_contra! hn
  have hx : |X| ≤ 1 := by nlinarith [sq_abs X,sq_nonneg Y]
  have hy' : Y ≤ 1 := by nlinarith [sq_nonneg X]
  have hx' : |(f L).1| ≤ R := by
    change |L*X| ≤ R
    rw [abs_mul,abs_of_nonneg hL.1]
    nlinarith [hL.1]
  have hh : q (f L) ≤ R := by
    change 1+L*Y ≤ R
    nlinarith [hL.1]
  exact (hb _ hx' ⟨h₁.trans hq',hh⟩).ne he'

theorem high_bound (h : small t) (hq : Large t Q) (hu : Q < S)
    (hR : 2 ≤ R) (hb : Below t S Q R) :
    cycleHausdorffDist ((ref (data t S)).rootOrbit Q) H ≤ Real.pi * (4/R) := by
  rw [ref_oval (band h hq hu)]
  refine spherical_bound hR (fun _ hz => level_pos (basic h (hq.mono hu.le)) hz) ?_
    (bottom h hq hu hR hb) (fun _ _ => ray_hit h hq hu hR hb)
  intro z hz hm
  exact lt_of_not_ge fun hn => (hb z hn hm).ne hz.2

theorem converge (h : small t) (hε : 0 < ε) :
    ∃ M : ℝ, Large t M ∧ ∀ Q ≥ M, ∀ S > Q,
      cycleHausdorffDist ((ref (data t S)).rootOrbit Q) H < ε := by
  obtain ⟨R,hR⟩ := exists_gt (max 2 (4*Real.pi/ε))
  have h₂ := (le_max_left _ _).trans_lt hR
  have hπ := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)
  have hR₀ : 0 < R := by linarith
  obtain ⟨M,hM,hb⟩ := below_eventually h h₂.le
  refine ⟨M,hM,fun Q hQ S hS =>
    (high_bound h (hM.mono hQ) hS h₂.le (hb _ hQ _ hS)).trans_lt ?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ hR₀]
  linarith

end CrossZero.Power.Positive
