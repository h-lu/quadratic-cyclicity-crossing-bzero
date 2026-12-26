module

public import CrossZero.FiniteOrientation

@[expose] public section

/-! Uniformizing the finite interior. The physical conditions in
Band are inward persistent, including during a change of height
scale. The lower bound on 1+kQ may be arbitrarily small but fixed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc

def Band (C ε : ℝ) (p : Params) (Q : ℝ) :=
  |p.α*Real.sqrt Q| ≤ C ∧ -1+ε ≤ p.k*Q ∧ p.k*Q ≤ C

variable {C ε Q R : ℝ} {p : Params}

lemma Band.inward (h : Band C ε p R) (he : ε ≤ 1) (hq : 0 < Q) (hr : Q ≤ R) :
    Band C ε p Q := by
  have hc := (abs_nonneg _).trans h.1
  refine ⟨le_trans ?_ h.1,?_⟩
  · rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (abs_nonneg _)
  rcases le_total 0 p.k with hk|hk
  · exact ⟨le_trans (by linarith) (mul_nonneg hk hq.le),
      le_trans (mul_le_mul_of_nonneg_left hr hk) h.2.2⟩
  exact ⟨h.2.1.trans (mul_le_mul_of_nonpos_left hr hk),(mul_nonpos_of_nonpos_of_nonneg hk hq.le).trans hc⟩

def inverse (Q : ℝ) := (Real.sqrt Q)⁻¹

lemma inverse_small : Tendsto inverse atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

lemma inverse_pos (hq : 0 < Q) : 0 < inverse Q := inv_pos.mpr (Real.sqrt_pos_of_pos hq)

lemma inverse_sq (hq : 0 < Q) : (inverse Q)^2 = Q⁻¹ := by
  rw [inverse,inv_pow,Real.sq_sqrt hq.le]

variable {ι : Type*} {U : Ultrafilter ι} {f : ι → Params} {u : ι → ℝ}

theorem Band.finite (he : 0 < ε) (hf : Tendsto f (U : Filter ι) (𝓝 0))
    (hu : Tendsto u (U : Filter ι) atTop)
    (h : ∀ᶠ i in (U : Filter ι), Band C ε (f i) (u i)) :
    ∃ a k, Finite (U : Filter ι) f (fun i => inverse (u i)) u a k 1 := by
  obtain ⟨a,_,ha⟩ := ultra_limit (isCompact_Icc (a := -C) (b := C))
    (f := fun i => (f i).α*Real.sqrt (u i)) (h.mono fun _ hi => abs_le.mp hi.1)
  obtain ⟨k,hk,ht⟩ := ultra_limit (isCompact_Icc (a := -1+ε) (b := C))
    (f := fun i => (f i).k*u i) (h.mono fun _ hi => hi.2)
  have hp := hu.eventually (eventually_gt_atTop 0)
  refine ⟨a,k,hf,inverse_small.comp hu,hp.mono (fun _ hi => inverse_pos hi),?_,?_,?_,?_⟩
  · simpa only [inverse,div_inv_eq_mul] using ha
  · refine ht.congr' ?_
    filter_upwards [hp] with i hi
    rw [inverse_sq hi,div_inv_eq_mul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp] with i hi
    rw [inverse_sq hi,inv_mul_cancel₀ hi.ne']
  exact ⟨one_pos,by unfold base;linarith [hk.1]⟩

end CrossZero.UpperArc
