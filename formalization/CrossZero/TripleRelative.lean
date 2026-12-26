module

public import CrossZero.TripleOrdinary

@[expose] public section

/-! Endpoint estimates relative to the opening. No lower bound on
the distance of B to the centre curve is used. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

structure Relative (F : Filter ι) (Y : ι → Data) (y : Data) : Prop where
  lim : Tendsto Y F (𝓝 y)
  rad : ∀ᶠ i in F, 0 < Center.rad (Y i).1
  gap : ∀ᶠ i in F, 0 < (Y i).1.1.2
  odd : Tendsto (fun i => (Y i).1.2/(Y i).1.1.2) F (𝓝 0)
  drift : Tendsto (fun i => (Y i).2/(Y i).1.1.2) F (𝓝 0)

namespace Relative
variable (r : Relative F Y y)
include r

lemma expansion {T V W : Data → ℝ} (ht : ContinuousAt T y) (hv : ContinuousAt V y)
    (hw : ContinuousAt W y) :
    Tendsto (fun i => ((Y i).1.2*T (Y i)+(Y i).1.1.2*V (Y i)+(Y i).2*W (Y i))/(Y i).1.1.2)
      F (𝓝 (V y)) := by
  have hh := ((r.odd.mul (ht.tendsto.comp r.lim)).add
    (hv.tendsto.comp r.lim)).add (r.drift.mul (hw.tendsto.comp r.lim))
  rw [zero_mul,zero_mul,zero_add,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [r.gap] with i hi
  dsimp only [Function.comp_apply]
  field_simp

lemma affine {R : Data → ℝ} {m n : ℝ} (he : y = Corner.Pair.seed G A)
    (hf : Corner.Pair.Affine R m n) :
    Tendsto (fun i => (R (Y i)-Pole.rest R (Y i))/(Y i).1.1.2) F (𝓝 n) := by
  subst y
  obtain ⟨hs,hg,hr⟩ := hf.smooth G A
  have ht := r.expansion hs.continuousAt hg.continuousAt hr.continuousAt
  rw [hf.quad0] at ht
  exact ht.congr (fun i => by rw [Pole.split_axes R (Y i),add_sub_cancel_right])

lemma direct {R : Data → ℝ} {x : Axes} {l : ℝ} (he : y = (x,0))
    (hf : Peak.Direct R x l) :
    ∀ᶠ i in F, 0 < R (Y i) := by
  subst y
  obtain ⟨U,V,W,hU,hV,hW,_,hv,hh⟩ := hf
  have ht := r.expansion hU hV hW
  rw [hv] at ht
  filter_upwards [r.lim.eventually hh,r.rad,r.gap,ht.eventually (lt_mem_nhds one_pos)]
    with i hi ha hg hp
  rw [hi ha]
  exact (div_pos_iff_of_pos_right hg).mp hp

end Relative

namespace ScaleData
variable (s : ScaleData F P h K d a k)
include s

lemma relative (hc : 0 < c) (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ)) :
    Relative F (unpack c h P) (Center.origin a k 0 (γ-k) 0,0) := by
  let Y := unpack c h P
  have he : ∀ᶠ i in F, (Y i).1.1.2 = ((P i).B-Bstar (P i).k)/(h i)^2 ∧
      (Y i).1.2 = ((P i).b+(P i).α*q₀ (P i).k)/h i := by
    filter_upwards [s.positive,s.small_k.eventually
      (show ∀ᶠ k in 𝓝 (0:ℝ), 0 < 1+4*k from
        (show ContinuousAt (fun k : ℝ => 1+4*k) 0 by fun_prop).eventually
          (lt_mem_nhds (by norm_num))),s.small_k.eventually gain_positive] with i hi hk hi'
    have hf : coeff c (spatial (normalized c h P i)) = (P i).k := by
      change (c*(h i/c))^2*((P i).k/(h i)^2) = _
      rw [mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ (sq_pos_of_pos hi).ne']
    simp only [Y,unpack,Function.comp_apply,decodeZ,shape,hf]
    change (P i).B/(h i)^2 - (P i).k/(h i)^2/gain (P i).k = _ ∧
      (P i).b/h i+(P i).α/h i*q₀ (P i).k = _
    rw [div_right_comm,div_eq_iff hi'.ne' |>.mpr (star_mul hk).symm,sub_div]
    exact ⟨rfl,by ring⟩
  have hp : ∀ᶠ i in F, 0 < (Y i).1.1.2 := by
    filter_upwards [he,s.positive,s.pick] with i hi hh h₁
    exact hi.1.trans_gt (div_pos (sub_pos.mpr h₁.gap) (sq_pos_of_pos hh))
  refine ⟨s.unpack_limit c hg,s.positive.mono (fun _ hi => div_pos hi hc),hp,?_,?_⟩
  · have ht := (s.small_α.mul s.small).mul s.skew_limit
    rw [zero_mul,zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [he,s.positive,s.pick] with i hi hh h₁
    change _ = (Y i).1.2/(Y i).1.1.2
    rw [hi.1,hi.2,h₁.odd,Params.signedPhase]
    have := sub_pos.mpr h₁.gap
    field_simp
  have ht := (((s.small_α.mul (s.small.pow 2)).mul_const d).mul s.gain_limit)
  rw [zero_mul,zero_mul,zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [he,s.positive,s.pick,hp] with i hi hh h₁ h₂
  change ‖(P i).δ/(Y i).1.1.2‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos h₂]
  refine (div_le_div_of_nonneg_right h₁.drift h₂.le).trans_eq ?_
  rw [hi.1,Params.signedPhase]
  have := sub_pos.mpr h₁.gap
  field_simp

end ScaleData
end CrossZero.Realization
