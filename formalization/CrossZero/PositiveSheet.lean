module

public import CrossZero.PositiveBalance

@[expose] public section

/-! The weighted half-width, whose square is linear in the energy.
Its graph below the saddle lies below the line S-r on [2,S]. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

variable {t S Q r x y : ℝ}

def sheet (t S e r : ℝ) := √(2*(e-pot t S r))

lemma sheet_nonneg (t S e r : ℝ) : 0 ≤ sheet t S e r := sqrt_nonneg _
lemma sheet_mono (t S r : ℝ) : Monotone (fun e => sheet t S e r) :=
  fun _ _ h => Real.sqrt_le_sqrt (by linarith)
lemma sheet_pos : 0 < sheet t S x r ↔ pot t S r < x := by
  rw [sheet,sqrt_pos]; constructor <;> intro <;> linarith
lemma sheet_continuous (hr : 0 < r) (t S e : ℝ) : ContinuousAt (sheet t S e) r :=
  (continuousAt_const.mul (continuousAt_const.sub (V_cont (data t S) hr))).sqrt

lemma V'_bound (h : small t) (hs : Large t S) (hr : r ∈ Ioo 2 S) :
    -W (data t S) r * Power.force (data t S) r / r < S-r := by
  have hp := hs.pos h
  have hl : 0 < r := by linarith [hr.1]
  have ha := (div_lt_one hp).mpr hr.2
  have hb : 0 < r/S := div_pos hl hp
  have he : 1-r/S ≤ S-r := by
    rw [show 1-r/S = (S-r)/S by field_simp]
    exact div_le_self (sub_nonneg.mpr hr.2.le) (hs.one h).le
  have hz := Z_le h (show 1 ≤ r by linarith [hr.1])
  have hf : 0 < (1-r/S)*(r-1-r/S) := mul_pos (by linarith) (by linarith [hr.1])
  change -Z t r * Melnikov.force S r / r < _
  rw [Melnikov.force_factor hp,div_lt_iff₀ hl]
  have h₁ := mul_le_of_le_one_left hf.le hz
  have h₂ := mul_lt_mul_of_pos_left (show r-1-r/S < r by linarith) (sub_pos.mpr ha)
  linarith [mul_le_mul_of_nonneg_right he hl.le]

theorem saddle_sheet_le (h : small t) (hs : Large t S) (hl : 2 ≤ r) (hu : r ≤ S) :
    sheet t S (pot t S S) r ≤ S-r := by
  let g := fun s => pot t S s + (S-s)^2/2
  have hd (s : ℝ) (hs' : 0 < s) : HasDerivAt g
      (-W (data t S) s * Power.force (data t S) s / s - (S-s)) s := by
    refine ((V_deriv (basic h hs) hs').add
      ((((hasDerivAt_id' s).const_sub S).pow 2).div_const 2)).congr_deriv ?_
    norm_num; ring
  have hg : StrictAntiOn g (Icc 2 S) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs' =>
      (hd _ (by linarith [hs'.1])).continuousAt.continuousWithinAt) ?_
    intro s hs'
    rw [interior_Icc] at hs'
    rw [(hd s (by linarith [hs'.1])).deriv]
    exact sub_neg.mpr (V'_bound h hs hs')
  have he := hg.antitoneOn ⟨hl,hu⟩ ⟨hl.trans hu,le_rfl⟩ hu
  simp only [g,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at he
  rw [sheet,Real.sqrt_le_iff]
  exact ⟨sub_nonneg.mpr hu,by linarith⟩

lemma saddle_sheet_pos (h : small t) (hs : Large t S) (hl : 1/2 ≤ r) (hr : r < S) :
    0 < sheet t S (pot t S S) r := by
  rw [sheet_pos]
  rcases le_total r 4 with hu|hu
  · linarith [pot_middle h hs le_rfl ⟨hl,hu⟩,Z_pos t (show 0 < r by linarith)]
  exact V_strictMono (basic h hs) ⟨by linarith,hr.le⟩ ⟨by linarith,le_rfl⟩ hr

lemma sheet_sq (he : pot t S r ≤ x) : sheet t S x r ^ 2 = 2*(x-pot t S r) :=
  Real.sq_sqrt (by linarith)

lemma sheet_sq_ge (t S x r : ℝ) : 2*(x-pot t S r) ≤ sheet t S x r ^ 2 := by
  rcases le_total (pot t S r) x with h|h
  · exact (sheet_sq h).ge
  linarith [sq_nonneg (sheet t S x r)]

lemma sheet_diff_upper (h : y ≤ x) (hp : 0 < sheet t S x r) :
    sheet t S x r - sheet t S y r ≤ 2*(x-y)/sheet t S x r := by
  rw [le_div_iff₀ hp]
  have hv := sheet_sq (sheet_pos.mp hp).le
  nlinarith [mul_nonneg (sheet_nonneg t S y r) (sub_nonneg.mpr (sheet_mono t S r h)),
    sheet_sq_ge t S y r]

def gap (t S Q : ℝ) := pot t S S - pot t S Q
def diff (t S Q r : ℝ) := sheet t S (pot t S S) r - sheet t S (pot t S Q) r

lemma gap_pos (h : small t) (hs₀ : Large t S) (hQ : 2 ≤ Q) (hu : Q < S) : 0 < gap t S Q :=
  sub_pos.mpr (V_strictMono (basic h hs₀) ⟨hQ,hu.le⟩ ⟨hQ.trans hu.le,le_rfl⟩ hu)

lemma diff_nonneg (h : small t) (hs₀ : Large t S) (hQ : 2 ≤ Q) (hu : Q < S) (r : ℝ) : 0 ≤ diff t S Q r :=
  sub_nonneg.mpr (sheet_mono t S r (sub_pos.mp (gap_pos h hs₀ hQ hu)).le)

lemma diff_large (h : small t) (hs₀ : Large t S) (hl : 2 ≤ r) (hr : r ≤ Q) (hu : Q < S) :
    gap t S Q / (S-r) ≤ diff t S Q r := by
  have hs := hr.trans_lt hu
  have hq := hl.trans hr
  have h₁ : pot t S r ≤ pot t S Q := (V_strictMono (basic h hs₀)).monotoneOn ⟨hl,hs.le⟩ ⟨hq,hu.le⟩ hr
  have h₂ := sub_pos.mp (gap_pos h hs₀ hq hu)
  have hw := saddle_sheet_le h hs₀ hl hs.le
  have hv := sheet_mono t S r h₂.le
  rw [div_le_iff₀ (sub_pos.mpr hs)]
  have hsum : sheet t S (pot t S S) r + sheet t S (pot t S Q) r ≤ 2*(S-r) := by linarith
  have h₃ := mul_le_mul_of_nonneg_left hsum (diff_nonneg h hs₀ hq hu r)
  unfold gap diff
  unfold diff at h₃
  nlinarith [sheet_sq h₁,sheet_sq (h₁.trans h₂.le)]

lemma diff_cont (t S Q : ℝ) (hr : 0 < r) : ContinuousAt (diff t S Q) r :=
  (sheet_continuous hr _ _ _).sub (sheet_continuous hr _ _ _)

end CrossZero.Power.Positive
