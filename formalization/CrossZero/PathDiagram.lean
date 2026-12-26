module

public import CrossZero.PathExhaust

@[expose] public section

/-! A diagram in the original parameter. The classification is for
all periodic images, including any that might have been nonisolated. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
variable {F : ℝ → Params} {L M U : ℝ → Orbit} {D : Orbit} {i j e ρ ξ w t g : ℝ}

structure Diagram (F : ℝ → Params) (ρ ξ e i j : ℝ) (L M U : ℝ → Orbit) (D : Orbit) : Prop where
  birth : i ∈ Ioo (-e) 0
  fold : j ∈ Ioo 0 e
  inner : Tracks F L (Icc (-e) e)
  middle : Tracks F M (Ico (-e) j)
  outer : Tracks F U (Ioo i j)
  first : ∀ g ∈ Ico (-e) j, Qmax (L g) < Qmax (M g)
  next : ∀ g ∈ Ioo i j, Qmax (M g) < Qmax (U g)
  last : Qmax (L j) < Qmax D
  coalesce : Approaches M (𝓝[<] j) D ∧ Approaches U (𝓝[<] j) D
  contact : Nondegenerate F j D
  exactly : ∀ g, |g| ≤ e → ∀ Γ, IsPeriodicOrbit (F g).field Γ ∧ InTube H ρ Γ ↔
    Listed i j g (L g) (M g) (U g) D Γ
  near : ∀ g, |g| ≤ e → ∀ Γ, IsPeriodicOrbit (F g).field Γ → InTube H ρ Γ →
    cycleHausdorffDist Γ H < ξ

def rescale (w t : ℝ) := t / w

lemma rescale_c (w : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rescale w) := contDiff_id.div_const _

lemma rescale_eq (hw : 0 < w) (t : ℝ) : rescale w (w*t) = t := mul_div_cancel_left₀ t hw.ne'

lemma rescale_gt (hw : 0 < w) (i : ℝ) :
    Tendsto (rescale w) (𝓝[>] (w*i)) (𝓝[>] i) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : ContinuousWithinAt (rescale w) (Ioi (w*i)) (w*i) :=
      (rescale_c w).continuous.continuousWithinAt
    simpa only [rescale_eq hw] using hc.tendsto
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact (lt_div_iff₀ hw).mpr ((mul_comm i w).trans_lt hg)

lemma rescale_lt (hw : 0 < w) (j : ℝ) :
    Tendsto (rescale w) (𝓝[<] (w*j)) (𝓝[<] j) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : ContinuousWithinAt (rescale w) (Iio (w*j)) (w*j) :=
      (rescale_c w).continuous.continuousWithinAt
    simpa only [rescale_eq hw] using hc.tendsto
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact (div_lt_iff₀ hw).mpr (lt_of_lt_of_eq hg (mul_comm w j))

lemma rescale_bound (hw : 0 < w) (hg : |g| ≤ w*e) : |rescale w g| ≤ e := by
  rw [rescale,abs_div,abs_of_pos hw,div_le_iff₀ hw,mul_comm]
  exact hg

lemma rescale_mid (hw : 0 < w) (hg : g ∈ Ico (-(w*e)) (w*j)) :
    rescale w g ∈ Ico (-e) j :=
  ⟨(le_div_iff₀ hw).mpr (by rw [neg_mul,mul_comm];exact hg.1),
    (div_lt_iff₀ hw).mpr (hg.2.trans_eq (mul_comm _ _))⟩

lemma rescale_high (hw : 0 < w) (hg : g ∈ Ioo (w*i) (w*j)) :
    rescale w g ∈ Ioo i j :=
  ⟨(lt_div_iff₀ hw).mpr ((mul_comm _ _).trans_lt hg.1),
    (div_lt_iff₀ hw).mpr (hg.2.trans_eq (mul_comm _ _))⟩

lemma rescale_list (hw : 0 < w) (L M U D Γ : Orbit) :
    Listed i j (rescale w g) L M U D Γ ↔ Listed (w*i) (w*j) g L M U D Γ := by
  simp only [Listed,rescale,mem_Ioo,div_lt_iff₀ hw,lt_div_iff₀ hw,div_eq_iff hw.ne',
    mul_comm i w,mul_comm j w]

end CrossZero.Transition
