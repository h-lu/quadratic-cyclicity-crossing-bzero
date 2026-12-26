module

public import CrossZero.CutGeneral

@[expose] public section

/-! Transfer strict signs of the finite leading numerator and
one-sided divergence to the original first-return comparison. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T T' b g t : ℝ} {ι : Type*} {F : Filter ι} {p : ι → Params}
    {h u u' L : ι → ℝ}

namespace Finite
variable (s : Finite F p h u a k T)
include s

lemma lead_neg (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (hN : leadingN (bounded a k b g) T < 0) :
    ∀ᶠ i in F, deriv ((p i).D 1) (u i) < 0 := by
  obtain ⟨_,_,_,_,he⟩ := pair a s.regular 1 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨_,⟨f⟩,⟨r⟩⟩ := hc.exists
  let q := bounded a k b g
  have hn := (numerator_c (p := q) rfl f r).continuousAt.tendsto.comp (s.full_chart c hb hg)
  have h₀' := (numerator0 (p := q) rfl f r).trans_lt hN
  have h₁ := valid_pair rfl (s.full_chart c hb hg) f r (s.valid f.exit.scale hv)
  filter_upwards [hn.eventually (gt_mem_nhds h₀'),h₁,s.pos] with i hi h hp
  obtain ⟨d,hd,he⟩ := h.2.2.numerator_sign h.1
  rw [fullZoom_field f.exit.scale hp,fullZoom_height f.exit.scale hp,Params.D_deriv_factor] at he
  exact neg_of_mul_neg_right (he.trans_lt (mul_neg_of_pos_of_neg hd hi)) (sq_nonneg _)

lemma lead_pos (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (hN : 0 < leadingN (bounded a k b g) T) :
    ∀ᶠ i in F, 0 < deriv ((p i).D 1) (u i) := by
  obtain ⟨_,_,_,_,he⟩ := pair a s.regular 1 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨_,⟨f⟩,⟨r⟩⟩ := hc.exists
  let q := bounded a k b g
  have hn := (numerator_c (p := q) rfl f r).continuousAt.tendsto.comp (s.full_chart c hb hg)
  have h₀' := (numerator0 (p := q) rfl f r).trans_gt hN
  have h₁ := valid_pair rfl (s.full_chart c hb hg) f r (s.valid f.exit.scale hv)
  filter_upwards [hn.eventually (lt_mem_nhds h₀'),h₁,s.pos] with i hi h hp
  obtain ⟨d,hd,he⟩ := h.2.2.numerator_sign h.1
  rw [fullZoom_field f.exit.scale hp,fullZoom_height f.exit.scale hp,Params.D_deriv_factor] at he
  exact pos_of_mul_pos_right (he.trans_gt (mul_pos hd hi)) (sq_nonneg _)

lemma left_value (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (ho : OrdinaryAt (bounded a k b g).flip T)
    (hz : ∃ y ≥ foot a k T, quadratic (bounded a k b g) y = 0) :
    ∀ᶠ i in F, (p i).D 1 (u i) < 0 := by
  obtain ⟨_,hM,_,_,he⟩ := pair_slow a s.regular 0 0
  obtain ⟨c,hs,hc⟩ := he.exists
  obtain ⟨_,⟨f⟩,⟨r⟩⟩ := hc.exists
  obtain ⟨y,hy,hz⟩ := hz
  have ht := test_left_stop hs hM (s.full_chart c hb hg) f r (s.valid f.exit.scale hv)
    (Eventually.of_forall fun _ => rfl) ho hy hz
  filter_upwards [ht.eventually (eventually_lt_atBot 0),s.pos] with i hi hp
  rw [testD,fullZoom_field f.exit.scale hp,fullZoom_height f.exit.scale hp,Params.D_factor] at hi
  exact neg_of_mul_neg_right hi (sq_nonneg _)

lemma right_value (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (ho : OrdinaryAt (bounded a k b g) T)
    (hz : ∃ y ≥ foot (-a) k T, quadratic (bounded a k b g).flip y = 0) :
    ∀ᶠ i in F, 0 < (p i).D 1 (u i) := by
  obtain ⟨_,hM,_,_,he⟩ := pair_slow a s.regular 0 0
  obtain ⟨c,hs,hc⟩ := he.exists
  obtain ⟨_,⟨f⟩,⟨r⟩⟩ := hc.exists
  obtain ⟨y,hy,hz⟩ := hz
  have ht := test_right_stop hs hM (s.full_chart c hb hg) f r (s.valid f.exit.scale hv)
    (Eventually.of_forall fun _ => rfl) ho hy hz
  filter_upwards [ht.eventually (eventually_gt_atTop 0),s.pos] with i hi hp
  rw [testD,fullZoom_field f.exit.scale hp,fullZoom_height f.exit.scale hp,Params.D_factor] at hi
  exact pos_of_mul_pos_right hi (sq_nonneg _)


lemma high_gap (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g)) (hG : k < g) :
    ∀ᶠ i in F, Bstar (p i).k < (p i).B := by
  have hk : Tendsto (fun i => (p i).k) F (𝓝 0) := s.field.snd_nhds.fst_nhds
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1+4*x :=
    (show ContinuousAt (fun x : ℝ => 1+4*x) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have ht := hg.mul (Mixed.gain_smooth.continuousAt.tendsto.comp hk)
  rw [Mixed.gain_zero,mul_one] at ht
  filter_upwards [hk.eventually hh,hk.eventually Mixed.gain_positive,s.pos,
    s.force.eventually_lt ht hG] with i hi hp hh' he
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [Mixed.star_mul hi]
  rw [Function.comp_apply,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (pow_pos hh' 2)] at he
  exact he

end Finite
end CrossZero.UpperArc
