module

public import CrossZero.UpperFloor

@[expose] public section

/-! The compact central part of the reference levels is controlled
by differentiating the potential. This works uniformly through d = 0,
where the value of the unshifted primitive itself has a pole. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

variable {S : Data} {M r B k L : ℝ}

def Bounds (S : Data) (M : ℝ) : Prop :=
  S.c*M < 1/4 ∧ ∀ r ∈ Icc (1/2:ℝ) M, W S r ∈ Ioo (1/2:ℝ) 2

lemma power_bounds (M : ℝ) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ r ∈ Icc (1/2:ℝ) M, r ^ d ∈ Ioo (1/2:ℝ) 2 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r hr
  have hp : 0 < r := by linarith [hr.1]
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.2^z.1) (0,r) :=
    continuousAt_snd.rpow continuousAt_fst (Or.inl hp.ne')
  exact hc.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))

lemma Bounds.coeff (h : Bounds S M) (hb : Basic S) (hr : r ≤ M) :
    S.c*r < 1/4 := (mul_le_mul_of_nonneg_left hr hb.cnn).trans_lt h.1

lemma low_rise (h : Bounds S M) (hb : Basic S) (hm : 4 ≤ M) :
    StrictMonoOn (fun x => V S x + 8*x) (Icc (1/2:ℝ) 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact fun r hr => ((V_cont S (show 0 < r by linarith [hr.1])).add
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  intro r hr
  rw [interior_Icc] at hr
  have hp : 0 < r := by linarith [hr.1]
  have hu := hr.2.le.trans hm
  have hw := h.2 r ⟨hr.1.le,hu⟩
  have hf : force S r ≤ 3*r := by
    unfold force
    nlinarith [hr.1,mul_lt_mul_of_pos_right (h.coeff hb hu) hp]
  change 0 < deriv (V S + fun x => 8*x) r
  rw [((V_deriv hb hp).add ((hasDerivAt_id' r).const_mul 8)).deriv,
    div_add' _ _ _ hp.ne',div_pos_iff_of_pos_right hp]
  nlinarith [mul_le_mul_of_nonneg_left hf (W_pos S hp).le,
    mul_lt_mul_of_pos_right hw.2 hp]

lemma high_rise (h : Bounds S M) (hb : Basic S) :
    StrictMonoOn (fun x => V S x - x/8) (Icc (4:ℝ) M) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact fun r hr => ((V_cont S (show 0 < r by linarith [hr.1])).sub
      (continuousAt_id.div_const _)).continuousWithinAt
  intro r hr
  rw [interior_Icc] at hr
  have hp : 0 < r := by linarith [hr.1]
  have hw := h.2 r ⟨by linarith [hr.1],hr.2.le⟩
  have hf : force S r ≤ -r/2 := by
    unfold force
    nlinarith [hr.1,mul_lt_mul_of_pos_right (h.coeff hb hr.2.le) hp]
  change 0 < deriv (V S - fun x => x/8) r
  rw [((V_deriv hb hp).sub ((hasDerivAt_id' r).div_const 8)).deriv,
    sub_pos,lt_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hf (W_pos S hp).le,
    mul_lt_mul_of_pos_right hw.1 hp]

lemma middle (h : Bounds S M) (hb : Basic S) (hm : 1024 ≤ M) (hr : r ∈ Icc (1/2:ℝ) 4) :
    V S r + 8*W S r < V S M := by
  have hu : 4 ≤ M := by linarith
  have hl := (low_rise h hb hu).monotoneOn hr (right_mem_Icc.mpr (by norm_num)) hr.2
  have hh := (high_rise h hb).monotoneOn (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hw := (h.2 r ⟨hr.1,hr.2.trans hu⟩).2
  linarith [hr.1]

lemma saddle_exists (hm : 1024 ≤ M) (hk : k < 0) (hu : M < top k)
    (hdisc : 0 < 1+4*k) (hd : -2*B ∈ Ioo (-1:ℝ) 1) (hs : Bstar k < B)
    (hc : -k*M < 1/4)
    (hw : ∀ r ∈ Icc (1/2:ℝ) M, r ^ (-2*B) ∈ Ioo (1/2:ℝ) 2) :
    ∃ S : Data, Saddle S M ∧ S.U = top k ∧ ref S = (B,k,0,0,0) := by
  have ht : 64 ≤ top k := by linarith
  have he : (-2*B)*(top k - 2) < 2 := by
    have ha := mul_lt_mul_of_pos_right hs (show 0 < top k-2 by linarith)
    rw [star_top hk hdisc] at ha
    linarith
  obtain ⟨l,hl,hf⟩ := floor_exists ht he
  let S : Data := ⟨-2*B,Melnikov.c (top k),l,top k⟩
  have hb : Basic S := ⟨hd.1,(Melnikov.c_pos (by linarith : 1 < top k)).le,hl.1,hl.2,
    fun _ hr => Melnikov.high_force hr.1 hr.2⟩
  have hy : Bounds S M := ⟨by change Melnikov.c (top k)*M < 1/4; rwa [c_top hk hdisc],hw⟩
  have hz : V S M < V S S.U := V_strictMono hb ⟨by linarith,hu.le⟩
    ⟨show 2 ≤ top k by linarith,le_rfl⟩ hu
  refine ⟨S,⟨⟨hb,by linarith,hu,hz.trans hf,fun _ hr => middle hy hb hm hr⟩,
    hd.2,rfl,hf⟩,rfl,?_⟩
  simp [ref,S,c_top hk hdisc]

end CrossZero.Power.Upper
