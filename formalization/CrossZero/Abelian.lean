module

public import CrossZero.HalfWidth

@[expose] public section

/-! All integrals used here have finite endpoints. We integrate the
nonnegative square root with its real-valued zero extension. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

def density (S e : ℝ) (w : ℝ → ℝ) (r : ℝ) := w r * width S e r / r
def prim (S e : ℝ) (w : ℝ → ℝ) (r : ℝ) := ∫ y in floorQ S..r, density S e w y
def moment (S e : ℝ) (w : ℝ → ℝ) := prim S e w S

variable {S Q r m e : ℝ} {w : ℝ → ℝ}

lemma density_continuous (S e : ℝ) (hw : ContinuousOn w (Ioi 0)) :
    ContinuousOn (density S e w) (Ioi 0) := by
  intro r hr
  exact ((hw r hr).mul (width_continuous hr S e).continuousWithinAt).div
    continuousWithinAt_id (ne_of_gt hr)

lemma density_integrable (S e : ℝ) (hw : ContinuousOn w (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (density S e w) MeasureTheory.volume a b :=
  ((density_continuous S e hw).mono (show uIcc a b ⊆ Ioi (0:ℝ) from
    fun _ h => (lt_min ha hb).trans_le h.1)).intervalIntegrable

lemma prim_deriv (S e : ℝ) (hw : ContinuousOn w (Ioi 0)) (hr : 0 < r) :
    HasDerivAt (prim S e w) (density S e w r) r := by
  have hc := density_continuous S e hw
  exact intervalIntegral.integral_hasDerivAt_right
    (density_integrable S e hw (exp_pos _) hr)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hr) (hc.continuousAt (Ioi_mem_nhds hr))

lemma prim_upper (hQ : 64 ≤ Q) (hu : Q ≤ S) (hw : ContinuousOn w (Ioi 0)) :
    prim S (V S Q) w Q = moment S (V S Q) w := by
  have hp : 0 < Q := by linarith
  have hi : (∫ r in Q..S, density S (V S Q) w r) = 0 := by
    have hz : ∀ r ∈ uIcc Q S, density S (V S Q) w r = 0 := by
      rw [uIcc_of_le hu]
      intro r hr
      have h := (V_strictMono S).monotoneOn (show Q ∈ Icc (2:ℝ) S from ⟨by linarith,hu⟩)
        (show r ∈ Icc (2:ℝ) S from ⟨by linarith [hr.1],hr.2⟩) hr.1
      rw [density,width_zero h,mul_zero,zero_div]
    rw [intervalIntegral.integral_congr hz]
    simp
  unfold moment prim
  have he := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable S (V S Q) hw (show 0 < floorQ S from exp_pos _) hp)
    (density_integrable _ _ hw hp (hp.trans_le hu))
  rwa [hi,add_zero] at he

lemma prim_lower (hS : 1 < S) (hl : floorQ S ≤ m) (hm : m < 1/2)
    (he : V S m = e) (w : ℝ → ℝ) : prim S e w m = 0 := by
  have hz : ∀ r ∈ uIcc (floorQ S) m, density S e w r = 0 := by
    rw [uIcc_of_le hl]
    intro r hr
    have hr' : 0 < r := (exp_pos _).trans_le hr.1
    have h := (below_antitone hS).antitoneOn ⟨hr',hr.2.trans hm.le⟩
      ⟨hr'.trans_le hr.2,hm.le⟩ hr.2
    rw [density,width_zero (he.symm.trans_le h),mul_zero,zero_div]
  rw [prim,intervalIntegral.integral_congr hz]
  simp

lemma arrival_spec (hQ : 64 ≤ Q) (hu : Q < S) {σ : ℝ} (hσ : σ ≠ 0) :
    (ref S).arrival σ Q ∈ Ioo (floorQ S) (1/2) ∧
      V S ((ref S).arrival σ Q) = V S Q := by
  obtain ⟨ht,hb,γ,hd,hz,he,_⟩ := (ref_transShot hQ hu hσ).hits
  have hk := level_traps hQ hu hd hz _ (right_mem_Icc.mpr ht.le)
  rw [he] at hk
  have h := (level_strict hQ hu hk).1
  have he' := hk.2
  change E S (0,(ref S).arrival σ Q-1) = V S Q at he'
  simpa [q,E,Bottom] using And.intro (And.intro h hb.2) he'

end CrossZero.Melnikov
