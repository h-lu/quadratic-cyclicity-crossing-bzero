module

public import CrossZero.PowerTrapping

@[expose] public section

/-! Genuine closed reference shots over the explicit band. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power

variable {S : Data} {Q σ : ℝ} {z : Plane}

lemma level_turn (hQ : Band S Q) (hσ : σ ≠ 0)
    (hz : z ∈ level S Q) (hv : (ref S).vel σ z = 0) :
    (q z < 1/2 ∧ 0 < (ref S).acc σ z) ∨ (4 < q z ∧ (ref S).acc σ z < 0) := by
  have hp := level_pos hQ.basic hz
  have hx : z.1 = 0 := by
    change σ * (z.1 * q z + 0) = 0 at hv
    rw [add_zero,mul_eq_zero,or_iff_right hσ,mul_eq_zero,or_iff_left hp.ne'] at hv
    exact hv
  simp only [Params.acc,ref_eval,hx,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  rcases lt_or_ge (q z) (1/2) with hl|hl
  · exact Or.inl ⟨hl,mul_pos (sq_pos_of_ne_zero hσ)
      (mul_pos (hQ.basic.low hl.le) hp)⟩
  have hh : 4 < q z := by
    by_contra! h
    have := level_wide hQ hz hl h
    rw [hx,abs_zero] at this
    linarith
  exact Or.inr ⟨hh,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ)
    (mul_neg_of_neg_of_pos (hQ.basic.high (by linarith) (level_strict hQ hz).2) hp)⟩

theorem ref_transShot (hQ : Band S Q) (hσ : σ ≠ 0) :
    (ref S).transShot σ Q := by
  have hc := level_compact hQ
  obtain ⟨γ,hz,hd,hK⟩ := forward_complete (X := σ • (ref S).field) hc
    (start_mem hQ) (fun _ _ => level_traps hQ)
  have hm (t) (ht : 0 ≤ t) (he : q (γ t) = 1/2) : 4 < |(γ t).1| :=
    level_wide hQ (hK t ht) he.ge (by linarith)
  have ha : 1/2 < q (γ 0) := by rw [hz,q_upperTurn]; linarith [hQ.large]
  obtain ⟨l,hl,r,hr,hl',hr',hv,hw,hq⟩ :=
    Params.deep_excursion hc hK hd (fun _ => level_turn hQ hσ) ha
  obtain ⟨s,hs,hb⟩ := Params.bottom_of_excursion hσ
    (show |(ref S).δ| ≤ 1/16 by change |(0:ℝ)| ≤ 1/16; norm_num)
    hd hm hl hr hl' hr' hv hw hq
  obtain ⟨t,ht,hb',hn⟩ := clear_of_bottom hd (fun h => ha.not_ge h.2)
    (fun u hu' he he' => by have h := hm u hu' he'; rw [he,abs_zero] at h; linarith) hs.le hb
  have hd' : Segment (σ • (ref S).field) γ t := fun u hu' => hd u hu'.1
  have hit : FirstHit (σ • (ref S).field) (upperTurn (ref S).δ Q) Bottom t (γ t) :=
    ⟨ht,hb',γ,hd',hz,rfl,fun u hu' he => hn _ ⟨hu'.1.le,hu'.2⟩ ⟨he.1,he.2.le⟩⟩
  refine ⟨hQ.pos.ne',hσ,⟨t,ht,γ,hd',hz,hb',hn⟩,?_⟩
  rw [Params.shot,hit.eq_hit,ref_eval]
  change 0 < force S (q (γ t)) - S.d/2*(γ t).1^2
  rw [hb'.1,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  exact hQ.basic.low hb'.2.le

theorem ref_open (hQ : Band S Q) : (ref S).openTurn Q := by
  refine ⟨⟨hQ.pos,?_⟩,ref_transShot hQ one_ne_zero,ref_transShot hQ (by norm_num)⟩
  simpa [Params.Gq,G,ref,Params.α,Params.δ,Params.B,Params.k,Params.b,force]
    using hQ.basic.high (show 2 < Q by linarith [hQ.large]) hQ.upper

theorem ref_root (hQ : Band S Q) : (ref S).root Q := by
  have h := ref_open hQ
  exact ⟨h.1,h.passes,sub_eq_zero.mpr (Params.reversible_identity rfl rfl rfl h.passes)⟩

theorem ref_periodic (hQ : Band S Q) :
    ∃! Γ : Orbit, IsPeriodicOrbit (ref S).field Γ ∧ Qmax Γ = Q :=
  (ref_root hQ).periodic (by linarith [hQ.large])

end CrossZero.Power
