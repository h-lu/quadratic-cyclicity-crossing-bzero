module

public import CrossZero.StableEnergy

@[expose] public section

/-! Two regular reference flights, one on each side of the saddle. -/
noncomputable section
open Filter Set Topology Real
open scoped unitInterval
namespace CrossZero.Saddle
open Power.Negative

variable {d a : ℝ}

lemma graph_segment {X : QuadField} {f D : ℝ → ℝ} (ha : a < 0)
    (hd : ∀ x ∈ Icc a 0, HasDerivAt f (D x) x)
    (he : ∀ x ∈ Icc a 0, 0 < (X.eval (x,f x-1)).1 ∧
      (X.eval (x,f x-1)).2 = (X.eval (x,f x-1)).1 * D x) :
    ∃ T > 0, ∃ γ, Segment X γ T ∧ γ 0 = (a,f a-1) ∧ γ T = (0,f 0-1) ∧
      (∀ t ∈ Icc 0 T, ∃ x ∈ Icc a 0, γ t = (x,f x-1)) ∧
      ∀ t ∈ Ico 0 T, (γ t).1 < 0 := by
  let x := fun s : ℝ => a*(1-s)
  have hx (s) (hs : s ∈ I) : x s ∈ Icc a 0 := by
    unfold x; constructor <;> nlinarith [hs.1,hs.2]
  let γ := fun s => (x s,f (x s)-1)
  let b := fun s => -a / (X.eval (γ s)).1
  have hp (s) (hs : s ∈ I) : 0 < b s := div_pos (neg_pos.mpr ha) (he _ (hx s hs)).1
  have hγ (s) (hs : s ∈ I) : HasDerivAt γ (-a,D (x s)* -a) s := by
    have hdx : HasDerivAt x (-a) s :=
      (((hasDerivAt_id' s).const_sub 1).const_mul a).congr_deriv (by ring)
    exact hdx.prodMk (((hd _ (hx s hs)).comp s hdx).sub_const 1)
  have hc : ContinuousOn b I := by
    intro s hs
    have hX : ContinuousAt (fun z => X.eval (γ z)) s :=
      contDiff_quadField_eval.continuous.continuousAt.comp
        (f := fun z => (X,γ z)) (continuousAt_const.prodMk (hγ _ hs).continuousAt)
    exact (continuousAt_const.div hX.fst (he _ (hx s hs)).1.ne').continuousWithinAt
  have hd' (s) (hs : s ∈ I) : HasDerivAt γ (b s • X.eval (γ s)) s := by
    obtain ⟨hp',he'⟩ := he _ (hx s hs)
    apply (hγ _ hs).congr_deriv
    unfold b γ
    apply Prod.ext
    · exact (div_mul_cancel₀ _ hp'.ne').symm
    · rw [Prod.smul_snd,smul_eq_mul,he',← mul_assoc,div_mul_cancel₀ _ hp'.ne',mul_comm]
  obtain ⟨T,hT,η,hη,h0,h1,hh⟩ := reclock_strict (X := X) hp hc hd'
  refine ⟨T,hT,η,hη,by simpa [γ,x] using h0,by simpa [γ,x] using h1,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs,heq,_⟩ := hh _ ht
    exact ⟨x s,hx _ hs,heq⟩
  · intro t ht
    obtain ⟨s,hs,heq,hend⟩ := hh _ ⟨ht.1,ht.2.le⟩
    have hlt : s < 1 := hs.2.lt_of_ne (fun e => ht.2.ne (hend e))
    rw [heq]
    exact mul_neg_of_neg_of_pos ha (sub_pos.mpr hlt)

lemma lower_arc (h : Power.Negative.small d) (ha : a ∈ Ioo (-rad d) 0) :
    Clear (ref d).field (a,-1) ∧ (bottomHit ((ref d).field,(a,-1))).2 = (0,-1) := by
  have he (x : ℝ) (hx : x ∈ Icc a 0) :
      0 < ((ref d).field.eval (x,0-1)).1 ∧
      ((ref d).field.eval (x,0-1)).2 = ((ref d).field.eval (x,0-1)).1 * 0 := by
    rw [field,ref_X,ref_Y]
    simp only [sub_zero,mul_zero,and_true]
    have hp := (arc_pos h (x := x)).mpr (abs_lt.mpr
      ⟨ha.1.trans_le hx.1,hx.2.trans_lt (rad_pos h)⟩)
    have hd := h.1
    rw [arc,div_pos_iff_of_pos_right hd,mul_pos_iff_of_pos_left (by linarith : 0 < 1+d)] at hp
    exact hp
  obtain ⟨T,hT,γ,hγ,h0,h1,_,ht⟩ := graph_segment (f := fun _ => 0) (D := fun _ => 0)
    ha.2 (fun _ _ => hasDerivAt_const _ _) he
  simp only [zero_sub] at h0 h1
  have hb : Bottom (γ T) := by rw [h1]; norm_num [Bottom,q]
  have hhit : FirstHit (ref d).field (a,-1) Bottom T (γ T) :=
    ⟨hT,hb,γ,hγ,h0,rfl,fun t hs h' => (ht t ⟨hs.1.le,hs.2⟩).ne h'.1⟩
  refine ⟨⟨T,hT,γ,hγ,h0,hb,fun t hs h' => (ht _ hs).ne h'.1⟩,?_⟩
  rw [bottomHit,hhit.eq_hit]; exact h1

lemma upper_arc (h : Power.Negative.small d) (ha : a ∈ Ioo (-rad d) 0) :
    ∃ T > 0, ∃ γ, Segment ((-1:ℝ) • (ref d).field) γ T ∧
      γ 0 = (a,arc d a-1) ∧ γ T = (0,top d-1) ∧
      ∀ s ∈ Icc 0 T, 0 < q (γ s) ∧ ¬ ClosedBottom (γ s) := by
  have hd := h.1
  have hr := rad_pos h
  have h1 : 0 < 1+d := by linarith
  have hp (x : ℝ) (hx : x ∈ Icc a 0) : 0 < arc d x :=
    (arc_pos h).mpr (abs_lt.mpr ⟨ha.1.trans_le hx.1,hx.2.trans_lt hr⟩)
  have hf (x : ℝ) (_ : x ∈ Icc a 0) : HasDerivAt (arc d) (-(1+d)*x) x := by
    rw [show arc d = fun t => top d-(1+d)*t^2/2 from funext (arc_eq h)]
    exact (((((hasDerivAt_id' x).pow 2).const_mul (1+d)).div_const 2).const_sub _).congr_deriv
      (by ring)
  have he (x : ℝ) (hx : x ∈ Icc a 0) :
      0 < (((-1:ℝ) • (ref d).field).eval (x,arc d x-1)).1 ∧
      (((-1:ℝ) • (ref d).field).eval (x,arc d x-1)).2 =
        (((-1:ℝ) • (ref d).field).eval (x,arc d x-1)).1 * (-(1+d)*x) := by
    have hq : X (ref d) x (arc d x) = -arc d x/(1+d) := by
      rw [ref_X,arc]
      field_simp
      ring
    rw [QuadField.eval_smul,field,hq,ref_Y,neg_one_smul,Prod.fst_neg,Prod.snd_neg]
    constructor
    · exact neg_pos.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (hp x hx)) h1)
    · field_simp
  obtain ⟨T,hT,γ,hγ,h0,ht,hx,_⟩ := graph_segment ha.2 hf he
  have htop : arc d 0 = top d := by simp [arc_eq h]
  refine ⟨T,hT,γ,hγ,h0,by rwa [htop] at ht,?_⟩
  intro s hs
  obtain ⟨x,hx',he'⟩ := hx s hs
  rw [he']
  have hq : q (x,arc d x-1) = arc d x := by simp [q]
  refine ⟨hq.symm ▸ hp x hx', fun hl => ?_⟩
  have ex : x = 0 := hl.1
  have := hl.2
  rw [hq,ex,htop] at this
  linarith [top_large h]

end CrossZero.Saddle
