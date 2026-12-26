module

public import CrossZero.TriangleEnergy

@[expose] public section

/-! The regular ovals stay inside the fixed triangle. Zeros in the
box are precisely these ovals, without extra components at the base. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

variable {S : Data} {M Q r t L R K D : ℝ}

variable {z : Plane}

lemma side_energy (h : Window S M) (hr : 0 < q z) (hu : q z ≤ S.U)
    (hz : slopeLine S.U (q z) ≤ |z.1|) : V S S.U ≤ E S z := by
  have hw := W_pos S hr
  rcases hu.eq_or_lt with he|he
  · rw [E,he]
    exact le_add_of_nonneg_left (mul_nonneg (W_pos S h.saddle.pos).le (by positivity))
  have hd : 0 < defect S := by
    have hg := h.above
    rw [gap] at hg
    rw [defect,sub_pos,lt_div_iff₀ h.saddle.pole_pos,pole]
    linarith
  have hp := profile_le h.saddle hd hr he.le
  have hs := side_pos h.saddle he
  rw [profile_eq h.saddle hr he,div_le_iff₀ (sq_pos_of_pos hs),
    radicand,div_le_iff₀ hw] at hp
  have hh : 0 ≤ slopeLine S.U (q z) := mul_nonneg (Real.sqrt_nonneg _) hs.le
  have ht := (sq_le_sq₀ hh (abs_nonneg z.1)).mpr hz
  rw [slopeLine,mul_pow,Real.sq_sqrt (by linarith [h.large] : 0 ≤ S.U-2),sq_abs] at ht
  change pole S * side S (q z)^2 ≤ z.1^2 at ht
  rw [E]
  linarith [mul_le_mul_of_nonneg_right ht hw.le]

lemma interior_needed (h : Window S M) (hl : M ≤ Q) (hu : Q < S.U)
    (hq : 0 ≤ q z) (hq' : q z ≤ S.U) (he : residue S.U (S.d,Q) z ≤ 0) :
    S.l < q z ∧ |z.1| < slopeLine S.U (q z) := by
  have hp : 2 ≤ Q := by linarith [h.saddle.low]
  have hh := V_strictMono h.saddle.basic ⟨hp,hu.le⟩ ⟨hp.trans hu.le,le_rfl⟩ hu
  rw [residue_eq h,sub_nonpos] at he
  have hr : 0 < q z := by
    rcases hq.eq_or_lt with ht|ht
    · have hz : E S z = 0 := by
        simp [E,← ht,V,W,h.pos.ne']
      exact ((hz.symm.trans_le he).not_gt (negative h (by linarith : 0 < Q) hu.le)).elim
    exact ht
  refine ⟨?_,lt_of_not_ge fun hn => hh.not_ge ((side_energy h hr hq' hn).trans he)⟩
  by_contra! hn
  have hv := (below_antitone h.saddle.basic).antitoneOn ⟨hr,hn.trans h.saddle.basic.lt.le⟩
    ⟨h.saddle.basic.lp,h.saddle.basic.lt.le⟩ hn
  have ha : V S (q z) ≤ E S z :=
    le_add_of_nonneg_left (mul_nonneg (W_pos S hr).le (by positivity))
  exact (hh.trans h.saddle.floor).not_ge (hv.trans (ha.trans he))

lemma boundary_pos (h : Window S M) (hl : M ≤ Q) (hu : Q < S.U)
    (hz : z ∈ outline S.U) : 0 < residue S.U (S.d,Q) z := by
  by_contra! he
  obtain ⟨_,hq,hq'⟩ := box_iff.mp hz.1
  obtain ⟨ha,hb⟩ := interior_needed h hl hu hq hq' he
  exact hz.2.elim (h.saddle.basic.lp.trans ha).ne' hb.ne

theorem oval_iff (h : Window S M) (hl : M ≤ Q) (hu : Q < S.U) :
    z ∈ (ref S).rootOrbit Q ↔ z ∈ box S.U ∧ residue S.U (S.d,Q) z = 0 := by
  rw [ref_oval (h.saddle.band hl hu)]
  constructor
  · intro hz
    have hq := (level_pos h.saddle.basic hz).le
    have he : residue S.U (S.d,Q) z = 0 := by rw [residue_eq h]; exact sub_eq_zero.mpr hz.2
    have hx := (interior_needed h hl hu hq hz.1.2 he.le).2
    have hh := sub_le_self (1:ℝ) (div_nonneg hq h.saddle.pos.le)
    exact ⟨box_iff.mpr ⟨hx.le.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hh),hq,hz.1.2⟩,he⟩
  rintro ⟨hz,he⟩
  obtain ⟨_,hq,hq'⟩ := box_iff.mp hz
  have ht := (interior_needed h hl hu hq hq' he.le).1
  rw [residue_eq h] at he
  exact ⟨⟨ht.le,hq'⟩,sub_eq_zero.mp he⟩

end CrossZero.Power.Upper.Triangle
