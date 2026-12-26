module

public import CrossZero.PowerEnergy
public import CrossZero.SaddleLog

@[expose] public section

/-! Compact levels up to a finite upper saddle. The sign of the
exponent d may change, including d = 0. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

def Saddle (S : Data) (M : ℝ) : Prop :=
  Band S M ∧ S.d < 1 ∧ S.c = Melnikov.c S.U ∧ V S S.U < V S S.l

variable {S : Data} {M Q r x y : ℝ}

lemma Saddle.basic (h : Saddle S M) : Basic S := h.1.basic
lemma Saddle.low (h : Saddle S M) : 4 < M := h.1.large
lemma Saddle.high (h : Saddle S M) : M < S.U := h.1.upper
lemma Saddle.pos (h : Saddle S M) : 0 < S.U := by linarith [h.low,h.high]
lemma Saddle.span (h : Saddle S M) : S.l ≤ S.U := by linarith [h.basic.lt,h.low,h.high]
lemma Saddle.slope (h : Saddle S M) : S.d < 1 := h.2.1
lemma Saddle.floor (h : Saddle S M) : V S S.U < V S S.l := h.2.2.2
lemma Saddle.force_eq (h : Saddle S M) : force S = Melnikov.force S.U := by
  funext r
  rw [force,h.2.2.1]
  rfl

lemma Saddle.energy (h : Saddle S M) (hl : 2 ≤ Q) (hu : Q ≤ S.U) :
    V S Q ≤ V S S.U :=
  (V_strictMono h.basic).monotoneOn ⟨hl,hu⟩ ⟨hl.trans hu,le_rfl⟩ hu

lemma Saddle.middle (h : Saddle S M) (hl : 1/2 ≤ r) (hr : r ≤ 4) (hq : M ≤ Q) (hu : Q ≤ S.U) :
    V S r + 8*W S r < V S Q := by
  have hh : 2 ≤ M := by linarith [h.low]
  exact (h.1.middle hl hr).trans_le ((V_strictMono h.basic).monotoneOn
    ⟨hh,h.high.le⟩ ⟨hh.trans hq,hu⟩ hq)

lemma Saddle.band (h : Saddle S M) (hl : M ≤ Q) (hu : Q < S.U) : Band S Q :=
  ⟨h.basic,h.low.trans_le hl,hu,(h.energy (by linarith [h.low]) hu.le).trans_lt h.floor,
    fun _ hr => h.middle hr.1 hr.2 hl hu.le⟩

def sheet (S : Data) (e r : ℝ) := √(2*(e-V S r))

lemma sheet_nonneg (S : Data) (e r : ℝ) : 0 ≤ sheet S e r := sqrt_nonneg _
lemma sheet_mono (S : Data) (r : ℝ) : Monotone (fun e => sheet S e r) :=
  fun _ _ h => Real.sqrt_le_sqrt (by linarith)
lemma sheet_pos : 0 < sheet S x r ↔ V S r < x := by
  rw [sheet,sqrt_pos]; constructor <;> intro <;> linarith
lemma sheet_continuous (hr : 0 < r) (S : Data) (e : ℝ) : ContinuousAt (sheet S e) r :=
  (continuousAt_const.mul (continuousAt_const.sub (V_cont S hr))).sqrt

lemma V'_bound (h : Saddle S M) (hr : r ∈ Ioo 2 S.U) :
    -W S r * Power.force S r / r < S.U-r := by
  have hp := h.pos
  have hl : 0 < r := by linarith [hr.1]
  have ha := (div_lt_one hp).mpr hr.2
  have hb : 0 < r/S.U := div_pos hl hp
  have hw : W S r ≤ S.U :=
    ((Real.rpow_le_rpow_of_exponent_le (show 1 ≤ r by linarith [hr.1]) h.slope.le).trans_eq
      (Real.rpow_one r)).trans hr.2.le
  have hf : 0 < (1-r/S.U)*(r-1-r/S.U) := mul_pos (by linarith) (by linarith [hr.1])
  rw [h.force_eq,Melnikov.force_factor hp,div_lt_iff₀ hl]
  have h₁ := mul_le_mul_of_nonneg_right hw hf.le
  have h₂ := mul_lt_mul_of_pos_left (show r-1-r/S.U < r by linarith) (sub_pos.mpr ha)
  have he : S.U * (1-r/S.U) = S.U-r := by field_simp
  have h₃ := mul_lt_mul_of_pos_left h₂ hp
  rw [← mul_assoc,he,← mul_assoc,he] at h₃
  rw [← mul_assoc S.U,he] at h₁
  linarith

theorem saddle_sheet_le (h : Saddle S M) (hl : 2 ≤ r) (hu : r ≤ S.U) :
    sheet S (V S S.U) r ≤ S.U-r := by
  let g := fun s => V S s + (S.U-s)^2/2
  have hd (s : ℝ) (hs' : 0 < s) : HasDerivAt g
      (-W S s * Power.force S s / s - (S.U-s)) s := by
    refine ((V_deriv h.basic hs').add
      ((((hasDerivAt_id' s).const_sub S.U).pow 2).div_const 2)).congr_deriv ?_
    norm_num; ring
  have hg : StrictAntiOn g (Icc 2 S.U) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs' =>
      (hd _ (by linarith [hs'.1])).continuousAt.continuousWithinAt) ?_
    intro s hs'
    rw [interior_Icc] at hs'
    rw [(hd s (by linarith [hs'.1])).deriv]
    exact sub_neg.mpr (V'_bound h hs')
  have he := hg.antitoneOn ⟨hl,hu⟩ ⟨hl.trans hu,le_rfl⟩ hu
  simp only [g,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at he
  rw [sheet,Real.sqrt_le_iff]
  exact ⟨sub_nonneg.mpr hu,by linarith⟩

lemma saddle_sheet_pos (h : Saddle S M) (hl : 1/2 ≤ r) (hr : r < S.U) :
    0 < sheet S (V S S.U) r := by
  rw [sheet_pos]
  rcases le_total r 4 with hu|hu
  · linarith [h.middle hl hu h.high.le le_rfl,W_pos S (show 0 < r by linarith)]
  exact V_strictMono h.basic ⟨by linarith,hr.le⟩ ⟨by linarith,le_rfl⟩ hr

lemma sheet_sq (he : V S r ≤ x) : sheet S x r ^ 2 = 2*(x-V S r) :=
  Real.sq_sqrt (by linarith)

lemma sheet_sq_ge (S : Data) (x r : ℝ) : 2*(x-V S r) ≤ sheet S x r ^ 2 := by
  rcases le_total (V S r) x with h|h
  · exact (sheet_sq h).ge
  linarith [sq_nonneg (sheet S x r)]

lemma sheet_diff_upper (h : y ≤ x) (hp : 0 < sheet S x r) :
    sheet S x r - sheet S y r ≤ 2*(x-y)/sheet S x r := by
  rw [le_div_iff₀ hp]
  have hv := sheet_sq (sheet_pos.mp hp).le
  nlinarith [mul_nonneg (sheet_nonneg S y r) (sub_nonneg.mpr (sheet_mono S r h)),
    sheet_sq_ge S y r]

def gap (S : Data) (Q : ℝ) := V S S.U - V S Q
def diff (S : Data) (Q r : ℝ) := sheet S (V S S.U) r - sheet S (V S Q) r

lemma gap_pos (h : Saddle S M) (hQ : 2 ≤ Q) (hu : Q < S.U) : 0 < gap S Q :=
  sub_pos.mpr (V_strictMono h.basic ⟨hQ,hu.le⟩ ⟨hQ.trans hu.le,le_rfl⟩ hu)

lemma diff_nonneg (h : Saddle S M) (hQ : 2 ≤ Q) (hu : Q < S.U) (r : ℝ) : 0 ≤ diff S Q r :=
  sub_nonneg.mpr (sheet_mono S r (sub_pos.mp (gap_pos h hQ hu)).le)

lemma diff_large (h : Saddle S M) (hl : 2 ≤ r) (hr : r ≤ Q) (hu : Q < S.U) :
    gap S Q / (S.U-r) ≤ diff S Q r := by
  have hs := hr.trans_lt hu
  have hq := hl.trans hr
  have h₁ : V S r ≤ V S Q := (V_strictMono h.basic).monotoneOn ⟨hl,hs.le⟩ ⟨hq,hu.le⟩ hr
  have h₂ := sub_pos.mp (gap_pos h hq hu)
  have hw := saddle_sheet_le h hl hs.le
  have hv := sheet_mono S r h₂.le
  rw [div_le_iff₀ (sub_pos.mpr hs)]
  have hsum : sheet S (V S S.U) r + sheet S (V S Q) r ≤ 2*(S.U-r) := by linarith
  have h₃ := mul_le_mul_of_nonneg_left hsum (diff_nonneg h hq hu r)
  unfold gap diff
  unfold diff at h₃
  nlinarith [sheet_sq h₁,sheet_sq (h₁.trans h₂.le)]

lemma diff_cont (S : Data) (Q : ℝ) (hr : 0 < r) : ContinuousAt (diff S Q) r :=
  (sheet_continuous hr _ _).sub (sheet_continuous hr _ _)

end CrossZero.Power.Upper
