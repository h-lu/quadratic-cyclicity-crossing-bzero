module

public import CrossZero.TripleDrift

@[expose] public section

/-! With the displacement of b used in the finite tests, the
normalized odd coefficient approaches its value on the centre locus.
The lower scale is either bounded or set by a positive B. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

variable {k T c : ℝ}
structure ScaleData (F : Filter ι) (P : ι → Params) (h : ι → ℝ) (K d a k : ℝ) : Prop where
  param : Tendsto P F (𝓝 0)
  small : Tendsto h F (𝓝 0)
  positive : ∀ᶠ i in F, 0 < h i
  tilt : Tendsto (fun i => (P i).α/h i) F (𝓝 a)
  force : Tendsto (fun i => (P i).k/(h i)^2) F (𝓝 k)
  pick : ∀ᶠ i in F, Pick K d (P i)

namespace ScaleData
variable (s : ScaleData F P h K d a k)
include s

lemma B : Tendsto (fun i => (P i).B) F (𝓝 0) := s.param.fst_nhds
lemma small_k : Tendsto (fun i => (P i).k) F (𝓝 0) := s.param.snd_nhds.fst_nhds
lemma small_α : Tendsto (fun i => (P i).α) F (𝓝 0) := s.param.snd_nhds.snd_nhds.fst_nhds
lemma small_δ : Tendsto (fun i => (P i).δ) F (𝓝 0) := s.param.snd_nhds.snd_nhds.snd_nhds.snd_nhds

lemma tilt_pos : ∀ᶠ i in F, 0 < (P i).α/h i :=
  (s.pick.and s.positive).mono fun _ hi => div_pos hi.1.pos hi.2

lemma skew_limit : Tendsto (fun i => skew K (P i).k) F (𝓝 (skew K 0)) :=
  (skew_c K).tendsto.comp s.small_k

lemma gain_limit : Tendsto (fun i => gain (P i).k) F (𝓝 1) := by
  simpa only [gain_zero,Function.comp_def] using gain_smooth.continuousAt.tendsto.comp s.small_k

lemma slow_limit : Tendsto (fun i => (P i).b/h i) F (𝓝 (-a)) := by
  have hq : ContinuousAt q₀ 0 := by unfold q₀;fun_prop (disch := norm_num)
  have hg := s.B.sub (continuousAt_Bstar_zero.tendsto.comp s.small_k)
  have ht := ((s.tilt.mul hg).mul s.skew_limit).sub (s.tilt.mul (hq.tendsto.comp s.small_k))
  have he : q₀ 0 = 1 := by norm_num [q₀]
  rw [Bstar_zero,_root_.sub_zero,mul_zero,zero_mul,he,mul_one,zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [s.pick] with i hi
  have ho := hi.odd
  rw [Params.signedPhase] at ho
  dsimp only [Function.comp_apply]
  linear_combination -ho/h i

lemma star_limit : Tendsto (fun i => Bstar (P i).k/(h i)^2) F (𝓝 k) := by
  have ht := s.force.div s.gain_limit one_ne_zero
  rw [div_one] at ht
  have he : ∀ᶠ i in F, 0 < 1+4*(P i).k ∧ 0 < gain (P i).k :=
    s.param.eventually (show ∀ᶠ p : Params in 𝓝 0, 0 < 1+4*p.k ∧ 0 < gain p.k from
      (show ContinuousAt (fun p : Params => (p.B,p.k,p.α)) 0 by
        unfold Params.B Params.k Params.α;fun_prop).eventually gain_near)
  refine ht.congr' ?_
  filter_upwards [he] with i hi
  rw [Pi.div_apply,div_right_comm,div_eq_iff hi.2.ne' |>.mpr (star_mul hi.1).symm]

lemma gap_pos : ∀ᶠ i in F, Bstar (P i).k/(h i)^2 < (P i).B/(h i)^2 :=
  (s.pick.and s.positive).mono fun _ hi => div_lt_div_of_pos_right hi.1.gap (sq_pos_of_pos hi.2)

lemma large (ht : Tendsto (fun i => (P i).B/(h i)^2) F atTop) :
    FarScale F P h (fun i => Real.sqrt (P i).B) 0 := by
  have hv : ∀ᶠ i in F, 0 < (P i).B := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),s.positive] with i hi hp
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hp)).mp hi
  have hm : Tendsto (fun i => h i/Real.sqrt (P i).B) F (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp ht).sqrt
    rw [Real.sqrt_zero] at hh
    refine hh.congr' ?_
    filter_upwards [s.positive] with i hi
    rw [Function.comp_apply,inv_div,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hi.le]
  refine ⟨by simpa using s.B.sqrt,hv.mono fun _ hi =>
    ⟨Real.sqrt_pos_of_pos hi,(Real.sq_sqrt hi.le).symm⟩,hm,?_⟩
  have hh := s.slow_limit.mul hm
  rw [mul_zero] at hh
  exact hh.congr' (s.positive.mono fun _ hi => div_mul_div_cancel₀ hi.ne')

end ScaleData

theorem scales (s : ScaleData (U : Filter ι) P h K d a k) :
    (∃ γ, k ≤ γ ∧ Tendsto (fun i => (P i).B/(h i)^2) (U : Filter ι) (𝓝 γ)) ∨
      FarScale (U : Filter ι) P h (fun i => Real.sqrt (P i).B) 0 := by
  rcases unbounded_or_cap (fun i => (P i).B/(h i)^2) U with ht|⟨C,hC⟩
  · exact Or.inr (s.large ht)
  have he := (s.star_limit.eventually (lt_mem_nhds (sub_one_lt k))).and s.gap_pos
  obtain ⟨γ,_,hg⟩ := ultra_limit (f := fun i => (P i).B/(h i)^2) (isCompact_Icc (a := k-1) (b := C))
    ((he.and hC).mono fun _ hi => ⟨(hi.1.1.trans hi.1.2).le,hi.2⟩)
  exact Or.inl ⟨γ,le_of_tendsto_of_tendsto s.star_limit hg (s.gap_pos.mono fun _ hi => hi.le),hg⟩

end CrossZero.Realization
