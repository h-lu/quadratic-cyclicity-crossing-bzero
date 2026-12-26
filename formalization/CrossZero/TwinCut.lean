module

public import CrossZero.TwinDerivative

@[expose] public section

/-! Every strictly earlier regular turn is ordinary at the
limiting parameters. A nearby cut can use the same entrance maps. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {v c a k T M s : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}

lemma Regular.earlier (h : Regular k T) (hs : s ∈ Ioo (0:ℝ) T) : Regular k s :=
  ⟨hs.1,h.below (Ioo_subset_Icc_self hs)⟩

lemma Regular.foot_anti (h : Regular k T) (hs : s ∈ Ioo (0:ℝ) T) (a : ℝ) :
    foot a k T < foot a k s := by
  have hr (t) (ht : t ∈ Icc s T) : Regular k t :=
    ⟨hs.1.trans_le ht.1,h.below ⟨hs.1.le.trans ht.1,ht.2⟩⟩
  have hh : StrictMonoOn (E k) (Icc s T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hr t ht).E_deriv.continuousAt.continuousWithinAt
    intro t ht
    have he := hr t (interior_subset ht)
    rw [he.E_deriv.deriv]
    exact one_div_pos.mpr he.2
  exact energy_anti a k (h.earlier hs).E_pos
    (hh (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2)

lemma Touch.earlier (h : Touch p T) (hr : Regular p.k T)
    (hm : p.m = 1) (hd : p.δ = 0) (hs : s ∈ Ioo (0:ℝ) T) : BothOrd p s := by
  have hp := hr.earlier hs
  refine ⟨⟨hm,hd,(ordinary_iff _ _).mpr ⟨hp.foot_pos _,?_⟩⟩,
    hm,by simp [hd],(ordinary_iff _ _).mpr ⟨hp.foot_pos _,?_⟩⟩
  · intro t ht
    rw [h.left]
    exact mul_pos (sub_pos.mpr ((hr.foot_anti hs _).trans_le ht))
      (add_pos ((hp.foot_pos _).trans_le ht) (hr.foot_pos _))
  · intro t ht
    rw [h.right]
    exact mul_pos (sub_pos.mpr ((hr.foot_anti hs _).trans_le ht))
      (add_pos ((hp.foot_pos _).trans_le ht) (hr.foot_pos _))

lemma Side.move (f : Side w c v a k T) :
    ∀ᶠ s in 𝓝 T, ∃ g : Side w c v a k s, g.L = f.L := by
  have ht : ContinuousAt (fun t => ((a,k),t)) T := by fun_prop
  filter_upwards [ht.eventually f.entrance.rebase] with s hs
  exact ⟨⟨f.L,f.ε,hs,f.level,f.exit,f.norm,f.valid⟩,rfl⟩

end CrossZero.UpperArc
