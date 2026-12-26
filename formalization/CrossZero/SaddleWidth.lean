module

public import CrossZero.EndpointBalance

@[expose] public section

/-! Quantitative comparison of the square roots at a regular level
and the finite saddle. A line controls the saddle width globally. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov
variable {S Q r x y : ℝ}

lemma force_saddle (hS : 0 < S) : force S S = 0 := by
  rw [force_factor hS,div_self hS.ne',sub_self,zero_mul]

theorem saddle_width_le (hS : 1 < S) (hr : 0 < r) (hu : r ≤ S) :
    width S (V S S) r ≤ S-r := by
  have hs : 0 < S := by linarith
  have h := log_le_sub_one_of_pos (div_pos hr hs)
  rw [log_div hr.ne' hs.ne'] at h
  have hc : c S ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hS.le (c_pos hS).le
    linarith [c_mul hS]
  have he : 2*(V S S-V S r) =
      c S*(S-r)^2 + 2*(1-r/S+log r-log S) := by
    unfold V c
    field_simp
    ring
  rw [width,sqrt_le_iff,he]
  exact ⟨sub_nonneg.mpr hu,by linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (S-r))]⟩

lemma saddle_width_pos (hS : 64 ≤ S) (hl : 1/2 ≤ r) (hr : r < S) :
    0 < width S (V S S) r := by
  rw [width_pos]
  rcases le_total r 4 with hu|hu
  · linarith [V_middle (show 1 < S by linarith) hl hu,V_high hS le_rfl]
  exact V_strictMono S ⟨by linarith,hr.le⟩ ⟨by linarith,le_rfl⟩ hr

lemma width_sq (he : V S r ≤ x) : width S x r ^ 2 = 2*(x-V S r) :=
  Real.sq_sqrt (by linarith)

lemma width_sq_ge (S x r : ℝ) : 2*(x-V S r) ≤ width S x r ^ 2 := by
  rcases le_total (V S r) x with h|h
  · exact (width_sq h).ge
  linarith [sq_nonneg (width S x r)]

lemma width_diff_upper (h : y ≤ x) (hp : 0 < width S x r) :
    width S x r - width S y r ≤ 2*(x-y)/width S x r := by
  rw [le_div_iff₀ hp]
  have hv := width_sq (width_pos.mp hp).le
  nlinarith [mul_nonneg (width_nonneg S y r) (sub_nonneg.mpr (width_mono S r h)),
    width_sq_ge S y r]

def gap (S Q : ℝ) := V S S - V S Q
def diff (S Q r : ℝ) := width S (V S S) r - width S (V S Q) r

lemma gap_pos (hQ : 2 ≤ Q) (hu : Q < S) : 0 < gap S Q :=
  sub_pos.mpr (V_strictMono S ⟨hQ,hu.le⟩ ⟨hQ.trans hu.le,le_rfl⟩ hu)

lemma diff_nonneg (hQ : 2 ≤ Q) (hu : Q < S) (r : ℝ) : 0 ≤ diff S Q r :=
  sub_nonneg.mpr (width_mono S r (sub_pos.mp (gap_pos hQ hu)).le)

lemma diff_large (hl : 2 ≤ r) (hr : r ≤ Q) (hu : Q < S) :
    gap S Q / (S-r) ≤ diff S Q r := by
  have hs := hr.trans_lt hu
  have hq := hl.trans hr
  have h₁ := (V_strictMono S).monotoneOn ⟨hl,hs.le⟩ ⟨hq,hu.le⟩ hr
  have h₂ := sub_pos.mp (gap_pos hq hu)
  have hw := saddle_width_le (show 1 < S by linarith) (show 0 < r by linarith) hs.le
  have hv := width_mono S r h₂.le
  rw [div_le_iff₀ (sub_pos.mpr hs)]
  have hsum : width S (V S S) r + width S (V S Q) r ≤ 2*(S-r) := by linarith
  have h₃ := mul_le_mul_of_nonneg_left hsum (diff_nonneg hq hu r)
  unfold gap diff
  unfold diff at h₃
  nlinarith [width_sq h₁,width_sq (h₁.trans h₂.le)]

lemma diff_cont (S Q : ℝ) (hr : 0 < r) : ContinuousAt (diff S Q) r :=
  (width_continuous hr _ _).sub (width_continuous hr _ _)

end CrossZero.Melnikov
