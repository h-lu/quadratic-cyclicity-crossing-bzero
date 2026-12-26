module

public import CrossZero.ClosedChamber

@[expose] public section

/-! Scalar obstructions cannot be crossed by the physical orbit. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

lemma Segment.trapped {X : QuadField} {S : Set Plane} {γ : ℝ → Plane} {T : ℝ}
    (hγ : Segment X γ T) (hS : IsClosed S) (h0 : γ 0 ∈ S)
    (h : ∀ z ∈ S, ∃ d > 0, ∃ f, Segment X f d ∧ f 0 = z ∧ ∀ t ∈ Icc 0 d, f t ∈ S) :
    ∀ t ∈ Icc 0 T, γ t ∈ S := by
  have hc : IsClosed ((γ ⁻¹' S) ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hS
  apply hc.Icc_subset_of_forall_mem_nhdsWithin h0
  intro t ht
  obtain ⟨d,hd,f,hf,he,hs⟩ := h (γ t) ht.1
  have ht' := ht.2
  have hg : Segment X (fun s => γ (t+s)) (T-t) := by
    intro s hs
    exact HasDerivAt.comp_const_add t s
      (hγ _ ⟨add_nonneg ht'.1 hs.1,by linarith [hs.2]⟩)
  filter_upwards [Ioo_mem_nhdsGT ht'.2,Ioo_mem_nhdsGT (lt_add_of_pos_right t hd)] with s hu hv
  have hm : s-t ∈ Icc (0:ℝ) d := ⟨sub_nonneg.mpr hu.1.le,by linarith [hv.2]⟩
  have he' := hf.unique hg (by simpa using he) hm
    ⟨hm.1,sub_le_sub hu.2.le le_rfl⟩
  rw [add_sub_cancel] at he'
  change γ s ∈ S
  exact he' ▸ hs _ hm

namespace Horizontal
variable {c r l v ε : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

theorem Strip.blocked (s : Strip b c p r ε) (hl : 0 < l)
    (hv : v ∈ Icc (-ε) ε) (h : ¬∀ u ∈ Icc l r, 0 < b.heightSpeed c p u)
    {γ : ℝ → Plane} {T : ℝ} (hγ : Segment (p.actual c).field γ T)
    (h0 : γ 0 = b.read c p l v) :
    ∀ t ∈ Icc 0 T, (γ t).1 < 0 := by
  push Not at h
  obtain ⟨u,hu,hs⟩ := h
  have h' := s.sub hu.2
  have hz : γ 0 ∈ chamber b c p u ε := ⟨l,⟨hl,hu.1⟩,v,hv,h0⟩
  exact fun _ ht => h'.chamber_negative (hγ.trapped h'.chamber_closed hz
    (fun _ h => h'.stay_piece hs h) _ ht)

end Horizontal
end CrossZero
