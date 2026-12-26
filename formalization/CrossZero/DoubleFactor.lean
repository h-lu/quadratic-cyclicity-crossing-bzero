module

public import CrossZero.DoubleStop

@[expose] public section

/-! A smooth, nonnegative weight whose positivity is equivalent to
traversability on the whole angular interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}

lemma D_pos_ref (c : ℝ) (hp : 0 < w) (hw : w ≠ 1) : 0 < D c baseP w := by
  rw [D_ref c hp]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hw)) hp

lemma before (c : ℝ) (hp : 0 < low κ) (hw : w < 1) :
    ∀ᶠ p in 𝓝 baseP, Allowed c κ p w := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  exact (D_c c (hp.trans_le hx.1) 1).continuousAt.eventually
    (lt_mem_nhds (D_pos_ref c (hp.trans_le hx.1) (hx.2.trans_lt hw).ne))

structure Factor (c κ : ℝ) where
  B : Family → ℝ
  smooth : ContDiff ℝ 16 B
  good : ∀ᶠ p in 𝓝 baseP, Good c κ p B

theorem factors (c : ℝ) : ∀ᶠ κ in 𝓝[>] (0:ℝ), Nonempty (Factor c κ) := by
  obtain ⟨g⟩ := kernel c
  filter_upwards [g.laws,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with κ he hκ
  obtain ⟨hk,hk'⟩ := hκ
  have hp : 0 < low κ := by unfold low;linarith
  have hh : 1 < high κ := by unfold high;linarith
  have hh' := one_pos.trans hh
  have hs := before c hp (show start κ < 1 by unfold start;linarith)
  have ht : ∀ᶠ p in 𝓝 baseP, 0 < D c p (high κ) :=
    (continuousAt_id.prodMk continuousAt_const).eventually
      ((D_c c hh' 1).continuousAt.eventually (lt_mem_nhds (D_pos_ref c hh' hh.ne')))
  refine ⟨⟨g.pull κ,g.pull_c κ,?_⟩⟩
  have hl : low κ ≤ start κ := by unfold low start;linarith
  filter_upwards [he,hs,ht] with p he hs ht
  refine ⟨hk,hp,hs,ht,?_,?_⟩
  · intro w hw
    obtain ⟨d,hd,he⟩ := he w ⟨hl.trans hw.1,hw.2⟩
    have hu : -coord κ w - 2 ≤ 0 := by
      have := (le_div_iff₀ hk).mpr (show -2*κ ≤ w-1 by unfold start at hw;linarith [hw.1])
      unfold coord;linarith
    rw [source,Real.smoothTransition.zero_of_nonpos hu,zero_sub] at he
    exact ⟨d,hd,he⟩
  · intro w hw hd
    refine positive_transport (G := D c p) (R := fun t => source (coord κ t))
      (B := fun t => g.pull κ (p,t)) hp (hl.trans hw.1) (D_cont c p) (g.pull_pos hk p) ?_
    exact fun t ht => ⟨hd t ht,Real.smoothTransition.nonneg _,he _ (Icc_subset_Icc_right hw.2 ht)⟩

namespace Factor
variable (b : Factor c κ)
include b

lemma valid : Good c κ baseP b.B := b.good.self_of_nhds
lemma pos : 0 < κ := b.valid.kp
lemma lp : 0 < low κ := b.valid.lp
lemma high_gt : 1 < high κ := by unfold high;linarith [b.pos]
lemma start_lt : start κ < 1 := by unfold start;linarith [b.pos]

lemma shut (hw : w ∈ Icc 1 (high κ)) : b.B (baseP,w) = 0 := by
  apply b.valid.stop ⟨b.start_lt.le.trans hw.1,hw.2⟩
  intro he
  have h := he 1 ⟨b.valid.low_lt.le.trans b.start_lt.le,hw.1⟩
  simp [D_ref c one_pos,f] at h

lemma zero : b.B (baseP,1) = 0 := b.shut (left_mem_Icc.mpr b.high_gt.le)

lemma enter (hw : w ∈ Ico (start κ) 1) : 0 < b.B (baseP,w) :=
  b.valid.positive w ⟨hw.1,hw.2.le.trans b.high_gt.le⟩ (before c b.lp hw.2).self_of_nhds

end Factor
end CrossZero.UpperArc.Double
