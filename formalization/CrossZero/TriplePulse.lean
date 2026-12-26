module

public import CrossZero.TripleOpen

@[expose] public section

/-! A strict logarithmic lower bound near the end of a fixed
field suffices. Its coefficient need not be uniform in the field. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

variable {e t r : ℝ} {q A B : ℝ → ℝ}

def Rising (p : Params) (Q : ℝ) :=
  ∀ᶠ p' in 𝓝 p, ∀ T ≥ Q, p'.openTurn T → 0 < deriv (p'.D 1) T

def Late (p : Params) (R : ℝ) :=
  ∃ Q > R, p.openTurn Q ∧ 0 < p.D 1 Q ∧ Rising p Q

lemma pulse (he : 0 < r) (hy : ∀ᶠ t in 𝓝[>] e, deriv q t * (t-e) < -r) :
    ∀ᶠ t in 𝓝[>] e, 0 < q t := by
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hy
  obtain ⟨x,hex,hxb⟩ := exists_between (show e < b from hb)
  let f (t : ℝ) := q t + r*Real.log (t-e)
  have hf (t) (ht : t ∈ Ioo e b) : deriv f t < 0 := by
    have h : deriv q t * (t-e) < -r := hh ht
    have hp := sub_pos.mpr ht.1
    have hn := neg_of_mul_neg_left (h.trans (neg_neg_of_pos he)) hp.le
    have hd := (differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt
    have hd' := (((hasDerivAt_id' t).sub_const e).log hp.ne').const_mul r
    rw [show deriv f t = _ from (hd.add hd').deriv]
    change deriv q t + r*(1/(t-e)) < 0
    rw [← mul_div_assoc,mul_one,add_div_eq_mul_add_div _ _ hp.ne']
    exact div_neg_of_neg_of_pos (by linarith) hp
  have hm : StrictAntiOn f (Ioo e b) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht => (differentiableAt_of_deriv_ne_zero (hf t ht).ne).continuousAt.continuousWithinAt)
      (fun t ht => hf _ (interior_subset ht))
  have ht : Tendsto (fun t => t-e) (𝓝[>] e) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi e)
      ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 e) (𝓝 e)).sub_const e))
    filter_upwards [self_mem_nhdsWithin] with t h
    exact sub_pos.mpr (show e < t from h)
  filter_upwards [Ioo_mem_nhdsGT hex,
    (Real.tendsto_log_nhdsGT_zero.comp ht).eventually (eventually_lt_atBot (f x/r))]
    with t h₁ h₂
  have hl := hm ⟨h₁.1,h₁.2.trans hxb⟩ ⟨hex,hxb⟩ h₁.2
  have hk : r*Real.log (t-e) < f x := (lt_div_iff₀' he).mp h₂
  change f x < q t + r*Real.log (t-e) at hl
  linarith

lemma late_of_rate (hA : ContinuousAt A e) (hB : ContinuousAt B e) (ha : 0 < A e)
    (h : ∀ᶠ t in 𝓝[>] e, R < q t ∧ p.openTurn (q t) ∧ Rising p (q t) ∧
      0 < B t ∧ deriv (p.D 1 ∘ q) t * (t-e) * B t = -A t) : Late p R := by
  have hs : 0 < |B e|+1 := by positivity
  let r := (A e/2)/(|B e|+1)
  have hr : 0 < r := div_pos (half_pos ha) hs
  have hd : ∀ᶠ t in 𝓝[>] e, deriv (p.D 1 ∘ q) t * (t-e) < -r := by
    filter_upwards [h,(hA.eventually (lt_mem_nhds (half_lt_self ha))).filter_mono
        nhdsWithin_le_nhds,(hB.abs.eventually (gt_mem_nhds (lt_add_one _))).filter_mono
        nhdsWithin_le_nhds] with t ⟨_,_,_,hp,hh⟩ ht hu
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [hh,neg_mul,neg_lt_neg_iff]
    exact (mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hu) hr).trans_eq
      (div_mul_cancel₀ _ hs.ne') |>.trans ht
  obtain ⟨t,⟨hx,ho,hp,_⟩,ht⟩ := (h.and (pulse hr hd)).exists
  exact ⟨q t,hx,ho,ht,hp⟩

end CrossZero.Realization
