module

public import CrossZero.CutPolynomial

@[expose] public section

/-! The regular cut rule after an interior contact. Use only
the strictly negative leading numerator on the left and the
divergent actual action on the right. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T T' b g β : ℝ} {ι : Type*} {F : Filter ι} {p : ι → Params}
    {h u u' L : ι → ℝ}


lemma signed_on_negative (hp : Tendsto p F (𝓝 0))
    (hk : ∀ᶠ i in F, (p i).k < 0) :
    ∀ᶠ i in F, 0 < (p i).α → 0 < (p i).B → 0 < (p i).signedPhase := by
  have ht : Tendsto (fun i => (p i).k) F (𝓝 0) := hp.snd_nhds.fst_nhds
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1+4*x :=
    (show ContinuousAt (fun x : ℝ => 1+4*x) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [ht.eventually hh,ht.eventually Mixed.gain_positive,hk] with i hi hg h ha hb
  have hn := neg_of_mul_neg_left (show Bstar (p i).k * Mixed.gain (p i).k < 0 from
    (Mixed.star_mul hi).trans_lt h) hg.le
  exact mul_pos ha (sub_pos.mpr (hn.trans hb))

lemma Peak.Prefix.of_neg {D : ℝ → ℝ} {x : ℝ} (h : 0 < β) (hn : deriv D x < 0) :
    Peak.Prefix D β x := ⟨fun _ hh => (hn.not_ge hh).elim,fun hh => (h.not_ge hh).elim⟩

lemma Peak.Prefix.of_pos {D : ℝ → ℝ} {x : ℝ} (h : 0 < β) (hp : 0 < D x) :
    Peak.Prefix D β x := ⟨fun _ _ => hp,fun hh => (h.not_ge hh).elim⟩

namespace Finite
variable (s : Finite F p h u a (-1) T)
include s

lemma force_negative : ∀ᶠ i in F, (p i).k < 0 := by
  filter_upwards [s.pos,s.force.eventually (gt_mem_nhds (neg_lt_zero.mpr one_pos))] with i hi hk
  exact ((div_neg_iff.mp hk).resolve_left (fun h => h.2.not_ge (sq_nonneg _))).1

lemma sign_at_cut (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hG : 0 < g) : ∀ᶠ i in F, 0 < (p i).α → 0 < (p i).signedPhase := by
  filter_upwards [signed_on_negative s.field s.force_negative,
    hg.eventually (lt_mem_nhds hG)] with i hi hh ha
  exact hi ha (((div_pos_iff.mp hh).resolve_right (fun h => h.2.not_ge (sq_nonneg _))).1)

lemma left_cut (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (ha : 0 ≤ a) (hB : 0 < b) (hG : 0 < g) :
    ∀ᶠ i in F, deriv ((p i).D 1) (u i) < 0 := by
  obtain ⟨_,_,_,_,he⟩ := pair a s.regular 1 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨_,⟨f⟩,⟨r⟩⟩ := hc.exists
  let q := bounded a (-1) b g
  have h₀ : leadingN q T < 0 := by
    rw [s.regular.leadingN_one (p := q) rfl]
    apply mul_neg_of_pos_of_neg (s.regular.factorN_pos _)
    exact sub_neg.mpr (lt_of_lt_of_le (neg_neg_of_pos (add_pos_of_pos_of_nonneg hB ha))
      (mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ g- -1)) (s.regular.slopeS_pos a).le))
  have hn := (numerator_c (p := q) rfl f r).continuousAt.tendsto.comp (s.full_chart c hb hg)
  have h₀' := (numerator0 (p := q) rfl f r).trans_lt h₀
  have h₁ := valid_pair rfl (s.full_chart c hb hg) f r (s.valid f.exit.scale hv)
  filter_upwards [hn.eventually (gt_mem_nhds h₀'),h₁,s.pos] with i hi h hp
  obtain ⟨d,hd,he⟩ := h.2.2.numerator_sign h.1
  rw [fullZoom_field f.exit.scale hp,fullZoom_height f.exit.scale hp,Params.D_deriv_factor] at he
  exact neg_of_mul_neg_right (he.trans_lt (mul_neg_of_pos_of_neg hd hi)) (sq_nonneg _)

lemma right_cut (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (ho : OrdinaryAt (bounded a (-1) b g) T)
    (hz : ∃ y ≥ foot (-a) (-1) T, quadratic (bounded a (-1) b g).flip y = 0) :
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

end Finite
end CrossZero.UpperArc
