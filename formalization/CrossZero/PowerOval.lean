module

public import CrossZero.PowerRealization

@[expose] public section

/-! Exact equality between a compact level in the strip and the
original reference orbit, including both extreme heights. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power

variable {S : Data} {Q σ : ℝ} {z : Plane}

lemma level_bounds (h : Band S Q) (hz : z ∈ level S Q) (hσ : σ ≠ 0) :
    q z ∈ Icc ((ref S).arrival σ Q) Q := by
  obtain ⟨⟨hl,hu⟩,he⟩ := arrival_spec h hσ
  have hp := level_pos h.basic hz
  have hk : W S (q z) * (z.1 ^ 2 / 2) + V S (q z) = V S Q := hz.2
  have hv : V S (q z) ≤ V S Q := by
    linarith [mul_nonneg (W_pos S hp).le (show 0 ≤ z.1^2/2 by positivity)]
  constructor
  · by_contra! hn
    exact ((below_antitone h.basic) ⟨hp,(hn.trans hu).le⟩
      ⟨h.basic.lp.trans hl,hu.le⟩ hn).not_ge (hv.trans_eq he.symm)
  by_contra! hn
  have hq : 2 ≤ Q := by linarith [h.large]
  exact ((V_strictMono h.basic) ⟨hq,h.upper.le⟩
    ⟨hq.trans hn.le,hz.1.2⟩ hn).not_ge hv

lemma ref_arc (h : Band S Q) (hσ : σ ∈ ({1,-1} : Set ℝ)) :
    z ∈ (ref S).arc σ Q '' Icc (0:ℝ) 1 ↔ z ∈ level S Q ∧ σ*z.1 ≤ 0 := by
  have hs : σ^2 = 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hσ
    rcases hσ with rfl|rfl <;> norm_num
  have hn : σ ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
  obtain ⟨ht,_,γ,hd,hz,he,hpre⟩ := (ref_transShot h hn).hits
  rw [← Params.arc_image hd hz ht]
  have hor := before_bottom h hs ht hd hz hpre
  have hlev := level_traps h hd hz
  constructor
  · rintro ⟨t,hmem,rfl⟩
    exact ⟨hlev _ hmem,hor _ hmem⟩
  rintro ⟨hk,hx⟩
  have hq := level_bounds h hk hn
  obtain ⟨t,hm,ht'⟩ := intermediate_value_Icc' ht.le
    (continuous_q.comp_continuousOn hd.continuousOn)
    (show q z ∈ Icc (q (γ (Params.shot (ref S) σ Q).1)) (q (γ 0)) by
      rw [hz,q_upperTurn,he]; simpa [q] using hq)
  change q (γ t) = q z at ht'
  have he' := level_width h.basic (hlev t hm)
  rw [ht',level_width h.basic hk] at he'
  have he'' : |σ*z.1| = |σ*(γ t).1| := by rw [abs_mul,abs_mul,he']
  rw [abs_of_nonpos hx,abs_of_nonpos (hor t hm)] at he''
  exact ⟨t,hm,Prod.ext (mul_left_cancel₀ hn (neg_injective he''.symm))
    (add_left_cancel ht')⟩

theorem ref_oval (h : Band S Q) : (ref S).rootOrbit Q = level S Q := by
  ext z
  rw [(ref_root h).cover (by linarith [h.large])]
  constructor
  · rintro ⟨σ,hσ,b,hb,he⟩
    exact ((ref_arc h hσ).mp ⟨b,hb,he⟩).1
  intro hz
  rcases le_total z.1 0 with hn|hp
  · exact ⟨1,by simp,(ref_arc h (σ := 1) (by simp)).mpr ⟨hz,by simpa⟩⟩
  exact ⟨-1,by simp,(ref_arc h (σ := -1) (by simp)).mpr ⟨hz,by simpa⟩⟩

lemma Band.between {L R : ℝ} (hl : Band S L) (hr : Band S R) (hq : Q ∈ Icc L R) :
    Band S Q := by
  have h₁ := hl.large.trans_le hq.1
  have h₂ := hq.2.trans_lt hr.upper
  have hm := (V_strictMono hl.basic).monotoneOn
  have hq' : Q ∈ Icc 2 S.U := ⟨by linarith,h₂.le⟩
  have h₃ := hm ⟨by linarith [hl.large],hl.upper.le⟩ hq' hq.1
  have h₄ := hm hq' ⟨by linarith [hr.large],hr.upper.le⟩ hq.2
  exact ⟨hl.basic,h₁,h₂,h₄.trans_lt hr.floor,
    fun _ h => (hl.middle h.1 h.2).trans_le h₃⟩

end CrossZero.Power
