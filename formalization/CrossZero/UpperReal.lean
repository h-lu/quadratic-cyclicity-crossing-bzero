module

public import CrossZero.UpperTrial
public import CrossZero.JoinFlight
public import CrossZero.ReclockInterval

@[expose] public section

/-! The upper passage is a segment of the original quadratic field.
It stays above q=1, so reaching Bottom is equivalent at its two ends. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c s T : ℝ} {X : QuadField} {z w : Plane}

def Above (X : QuadField) (z w : Plane) :=
  ∃ R > 0, ∃ γ, Segment X γ R ∧ γ 0 = z ∧ γ R = w ∧ ∀ t ∈ Icc 0 R, 1 < q (γ t)

lemma Above.reaches (h : Above X z w) : Reaches X z Bottom ↔ Reaches X w Bottom := by
  obtain ⟨R,hR,γ,hd,rfl,rfl,hh⟩ := h
  have hn (t) (ht : t ∈ Icc 0 R) (hb : Bottom (γ t)) : False := by linarith [hh t ht,hb.2]
  constructor
  · rintro ⟨⟨S,b⟩,hS,hb,η,he,h0,h1,hm⟩
    change 0 < S at hS
    have hr : R < S := by
      by_contra! hr
      exact hn S ⟨hS.le,hr⟩ (by rw [hd.unique he h0.symm ⟨hS.le,hr⟩
        (right_mem_Icc.mpr hS.le),h1];exact hb)
    have heq := he.unique hd h0 ⟨hR.le,hr.le⟩ (right_mem_Icc.mpr hR.le)
    refine ⟨(S-R,b),sub_pos.mpr hr,hb,fun t => η (R+t),?_,by simpa using heq,?_,?_⟩
    · intro t ht
      have ht' : R+t ∈ Icc 0 S := ⟨add_nonneg hR.le ht.1,by linarith [ht.2]⟩
      exact ((he _ ht').scomp t ((hasDerivAt_id' t).const_add R)).congr_deriv (one_smul _ _)
    · simpa using h1
    · exact fun t ht => hm _ ⟨add_pos hR ht.1,by change R+t < S;change t ∈ Ioo 0 (S-R) at ht;linarith [ht.2]⟩
  · exact fun hw => (Saddle.prepend_hit hR hd hn hw.spec).reaches

lemma Above.hit (h : Above X z w) (hw : Reaches X w Bottom) :
    (CrossZero.hit X z Bottom).2 = (CrossZero.hit X w Bottom).2 := by
  obtain ⟨R,hR,γ,hd,rfl,rfl,hh⟩ := h
  have hn (t) (ht : t ∈ Icc 0 R) (hb : Bottom (γ t)) : False := by linarith [hh t ht,hb.2]
  rw [(Saddle.prepend_hit hR hd hn hw.spec).eq_hit]

lemma actual_arc (hc : 0 < c) (hm : 0 < p.m) (h : Regular p.k T) (hs : 0 < s)
    {w : ℝ → Plane} (ha : Arc (pathField c) (pathDomain c) (p,s) (startPoint c p T) w) :
    Above (p.actual c).field (upperTurn p.δ (T/(c*p.m)^2)) (returnPoint c p (w 1)) := by
  let a (t : ℝ) := s*(c*p.m)/speed c p (w t)
  have hp (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < a t :=
    div_pos (mul_pos hs (mul_pos hc hm)) (ha.mem _ ht).2.1
  have hca : ContinuousOn a (Icc 0 1) := by
    intro t ht
    have hf := (speed_c (r := 1) c ((p,s),w t) (ha.mem _ ht).1).continuousAt.comp
      (f := fun r => ((p,s),w r)) (continuousAt_const.prodMk (ha.ode _ ht).continuousAt)
    exact (continuousAt_const.div hf (ha.mem _ ht).2.1.ne').continuousWithinAt
  let γ (t : ℝ) := returnPoint c p (w t)
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt γ (a t • (p.actual c).field.eval (γ t)) t :=
    (return_jet hc hm (ha.mem _ ht).1 (ha.mem _ ht).2.1 s).along (ha.ode _ ht)
  obtain ⟨R,hR,η,he,h0,h1,hη⟩ := Saddle.reclock hp hca hd
  refine ⟨R,hR,η,he,?_,h1,fun t ht => ?_⟩
  · rw [h0];unfold γ;rw [ha.start,returnPoint,start_original hc hm h]
  · obtain ⟨u,hu,hu'⟩ := hη t ht
    rw [hu'];unfold γ;rw [returnPoint,original_q]
    exact (one_lt_div (by positivity : 0 < (c*p.m)^2)).mpr (ha.mem _ hu).2.2

end CrossZero.UpperArc
