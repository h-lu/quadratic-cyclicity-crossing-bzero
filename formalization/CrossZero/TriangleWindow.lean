module

public import CrossZero.TriangleSigns

@[expose] public section

/-! At every sufficiently large fixed U and any prescribed interior
threshold, move the exponent up to the centre value from below. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

def exponent (U : ℝ) := 2/(U-2)
def model (U d : ℝ) : Data := ⟨d, Melnikov.c U,0,U⟩
def centre (U : ℝ) : Params := ref (model U (exponent U))

variable {S : Data} {M Q r t L R K D : ℝ}

variable {U d : ℝ}

lemma exponent_pos (hu : 2 < U) : 0 < exponent U := div_pos (by norm_num) (sub_pos.mpr hu)

lemma exponent_small : Tendsto exponent atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x-2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+2)] with x hx
    linarith
  exact hh.const_div_atTop 2

lemma gap_limit (hu : 2 < U) :
    Tendsto (fun d => 2-(U-2)*d) (𝓝[<] (exponent U)) (𝓝 0) := by
  have hc : Continuous (fun d => 2-(U-2)*d) := by fun_prop
  simpa only [exponent,mul_div_cancel₀ _ (sub_pos.mpr hu).ne',sub_self] using
    ((hc.tendsto (exponent U)).mono_left (nhdsWithin_le_nhds (s := Iio (exponent U))))

lemma window_of_bounds (hu : 1024 < U) (hm : 1024 ≤ M) (hm' : M < U)
    (hc : Melnikov.c U * 1024 < 1/4)
    (hw : ∀ r ∈ Icc (1/2:ℝ) 1024, r ^ d ∈ Ioo (1/2:ℝ) 2)
    (hd : 0 < d) (hd' : d < 1/4) (hg : 2-(U-2)*d ∈ Ioc (0:ℝ) 1) :
    ∃ S : Data, S.U = U ∧ S.d = d ∧ Window S M := by
  obtain ⟨l,hl,hf⟩ := floor_exists (by linarith : 64 ≤ U)
    (show d*(U-2)<2 by linarith [hg.1])
  let S : Data := ⟨d,Melnikov.c U,l,U⟩
  have hb : Basic S := ⟨by change -1 < d; linarith,
    (Melnikov.c_pos (by linarith : 1 < U)).le,hl.1,hl.2,fun _ hr => Melnikov.high_force hr.1 hr.2⟩
  have hy : Bounds S 1024 := ⟨hc,hw⟩
  have hz : V S 1024 < V S S.U := V_strictMono hb ⟨by norm_num,hu.le⟩
    ⟨show 2 ≤ U by linarith,le_rfl⟩ hu
  have hs : Saddle S 1024 :=
    ⟨⟨hb,by norm_num,hu,hz.trans hf,fun _ hr => middle hy hb le_rfl hr⟩,
      by change d<1; linarith,rfl,hf⟩
  exact ⟨S,rfl,rfl,⟨hs.band hm hm',hs.2⟩,by change 8 ≤ U; linarith,hd,hd'.le,hg.1,hg.2⟩

theorem windows :
    ∀ᶠ U : ℝ in atTop, ∀ M : ℝ, 1024 ≤ M → M < U →
      ∀ᶠ d in 𝓝[<] (exponent U), ∃ S : Data, S.U = U ∧ S.d = d ∧ Window S M ∧ Signs S M := by
  filter_upwards [eventually_gt_atTop 4096,
    exponent_small.eventually (eventually_eventually_nhds.mpr (power_bounds 1024)),
    exponent_small.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with U hu hw hd M hm hm'
  have hp : 0 < U := by linarith
  have ht : 2 < U := by linarith
  have hc : Melnikov.c U * 1024 < 1/4 := by
    rw [Melnikov.c]
    field_simp
    nlinarith
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds,
    eventually_mem_set.mpr (Ioo_mem_nhdsLT (exponent_pos ht)),
    (gap_limit ht).eventually_lt_const zero_lt_one,
    (gap_limit ht).eventually (signs_near (by linarith : 4 < M) hm')] with d hw' hd' hd₀ hg hs
  have he := (lt_div_iff₀ (sub_pos.mpr ht)).mp hd₀.2
  obtain ⟨S,hU,he',h⟩ := window_of_bounds (by linarith : 1024 < U) hm hm' hc hw' hd₀.1 hd'
    ⟨by linarith,hg.le⟩
  exact ⟨S,hU,he',h,hs S hU (by rw [gap,hU,he']) h⟩

theorem realize (h : Window S M) (hs : Signs S M) {G : Graphic} {ε : ℝ}
    (hc : ∀ Q ∈ Ico M S.U, cycleHausdorffDist ((ref S).rootOrbit Q) G < ε)
    {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (ref S), P p) :
    ∃ p : Params, P p ∧ Realizes p.field G 3 ε := by
  obtain ⟨b,D,L,Q,T,_,hl,hq,ht,hu,h₁,h₂,h₃,h₄⟩ := hs
  have ho : ∀ i j : Fin 3, i < j → ![L,Q,T] i ≤ ![M,L,Q] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact hq.le | exact False.elim (by revert hij; decide)
  have ha (i : Fin 3) : ![M,L,Q] i < ![L,Q,T] i ∧
      A S 1 b D (![M,L,Q] i) * A S 1 b D (![L,Q,T] i) < 0 := by
    fin_cases i
    · exact ⟨hl,mul_neg_of_neg_of_pos h₁ h₂⟩
    · exact ⟨hq,mul_neg_of_pos_of_neg h₂ h₃⟩
    exact ⟨ht,mul_neg_of_neg_of_pos h₃ h₄⟩
  have hb (i : Fin 3) (q) (he : q ∈ Icc (![M,L,Q] i) (![L,Q,T] i)) :
      Band S q ∧ cycleHausdorffDist ((ref S).rootOrbit q) G < ε := by
    have hh : q ∈ Ico M S.U := by
      fin_cases i <;> simp at he <;> constructor <;> linarith
    exact ⟨h.saddle.band hh.1 hh.2,hc _ hh⟩
  obtain ⟨p,hP,_,_,he⟩ := Power.realize_signs ho ha hb hp
  exact ⟨p,hP,he⟩

end CrossZero.Power.Upper.Triangle
