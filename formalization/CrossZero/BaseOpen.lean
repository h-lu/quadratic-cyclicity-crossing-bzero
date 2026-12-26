module

public import CrossZero.BaseOval

@[expose] public section

/-! The unperturbed oval has true lower arrivals for all finite Q ≥ 64. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov.Base
variable {Q σ : ℝ}

theorem ref_transShot (hQ : 64 ≤ Q) (hσ : σ ≠ 0) :
    (ref 1).transShot σ Q := by
  have hc := compact hQ
  obtain ⟨γ,hz,hd,hK⟩ := forward_complete (X := σ • (ref 1).field) hc
    (show upperTurn 0 Q ∈ oval Q from ⟨by rw [q_upperTurn]; linarith,E_turn 1 Q⟩) (fun _ _ => traps hQ)
  have hm (t) (ht : 0 ≤ t) (he : q (γ t) = 1/2) : 4 < |(γ t).1| :=
    wide hQ (hK t ht) he.ge (by linarith)
  have ha : 1/2 < q (γ 0) := by rw [hz,q_upperTurn]; linarith
  obtain ⟨l,hl,r,hr,hl',hr',hv,hw,hq⟩ :=
    Params.deep_excursion hc hK hd (fun _ => turn hQ hσ) ha
  obtain ⟨s,hs,hb⟩ := Params.bottom_of_excursion hσ
    (show |(ref 1).δ| ≤ 1/16 by change |(0:ℝ)| ≤ 1/16; norm_num)
    hd hm hl hr hl' hr' hv hw hq
  obtain ⟨t,ht,hb',hn⟩ := clear_of_bottom hd (fun h => ha.not_ge h.2)
    (fun u hu' he he' => by have h := hm u hu' he'; rw [he,abs_zero] at h; linarith) hs.le hb
  have hd' : Segment (σ • (ref 1).field) γ t := fun u hu' => hd u hu'.1
  have hit : FirstHit (σ • (ref 1).field) (upperTurn (ref 1).δ Q) Bottom t (γ t) :=
    ⟨ht,hb',γ,hd',hz,rfl,fun u hu' he => hn _ ⟨hu'.1.le,hu'.2⟩ ⟨he.1,he.2.le⟩⟩
  refine ⟨by linarith,hσ,⟨t,ht,γ,hd',hz,hb',hn⟩,?_⟩
  rw [Params.shot,hit.eq_hit,ref_eval]
  simp only [force,c]
  norm_num
  linarith [hb'.2]

theorem ref_open (hQ : 64 ≤ Q) : (ref 1).openTurn Q := by
  refine ⟨⟨by linarith,?_⟩,ref_transShot hQ one_ne_zero,ref_transShot hQ (by norm_num)⟩
  simp [Params.Gq,G,ref,Params.α,Params.δ,Params.B,Params.k,Params.b,c]
  linarith

theorem open_zero (hQ : 64 ≤ Q) : (0:Params).openTurn Q := by
  rw [← ref_one]
  exact ref_open hQ

theorem root_zero (hQ : 64 ≤ Q) : (0:Params).root Q := by
  have h := open_zero hQ
  exact ⟨h.1,h.passes,sub_eq_zero.mpr (Params.reversible_identity rfl rfl rfl h.passes)⟩

theorem FL_zero (hQ : 64 ≤ Q) : (0:Params).FL Q ∈ Ioo 0 (1/2) := by
  rw [← ref_one]
  obtain ⟨ht,hb,γ,hd,hz,he,_⟩ := (ref_transShot hQ one_ne_zero).hits
  have hk := (traps hQ hd hz _ (right_mem_Icc.mpr ht.le)).1
  rw [he] at hk
  simpa [q,Params.FL] using And.intro hk hb.2

lemma c_limit : Tendsto c atTop (𝓝 0) := by
  simpa [ref] using ref_tendsto.snd_nhds.fst_nhds.neg

set_option maxHeartbeats 540000 in
theorem scale_limit (hQ : 64 ≤ Q) :
    ∃ a : ℝ, a < 0 ∧ Tendsto (fun S => scale S Q) atTop (𝓝 a) := by
  have hc := c_limit
  have ht : Tendsto (fun S => (ref S).FL Q) atTop (𝓝 ((0:Params).FL Q)) := by
    have hh := (open_zero hQ).2.1.arrival_smooth.continuousAt.tendsto.comp
      (ref_tendsto.prodMk_nhds (tendsto_const_nhds (x := Q)))
    simpa only [Function.comp_def,Params.FL] using hh
  obtain ⟨hl,hu⟩ := FL_zero hQ
  have hf : Tendsto (fun S => force S ((ref S).FL Q)) atTop (𝓝 (1-(0:Params).FL Q)) := by
    simpa [force] using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).add (hc.mul (ht.pow 2))
  have hh : 0 < 1-(0:Params).FL Q := by linarith
  exact ⟨_,div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-2:ℝ)<0) hl) hh,
    (ht.const_mul (-2)).div hf hh.ne'⟩

end CrossZero.Melnikov.Base
