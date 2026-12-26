module

public import CrossZero.LineReference

@[expose] public section

/-! Arbitrarily small positive normal levels can be used on the
straight limiting orbit. The offset quotient remains positive. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Bridge
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {a c k l s T v : ℝ} {b : Chart K (n+1)}

structure Cut (b : Chart K (n+1)) (c v a k l T s : ℝ) : Prop where
  ray : Ray a k l
  reg : Regular k T
  part : s ∈ Ioo 0 (stop k l T)
  level : along b c a k l T s = v
  valid : Section.near b c (atLimit a k) (rayPoint k l T s)
  exact_label : ∃ A : Plane → ℝ, 0 < A (rayPoint k l T s) ∧
    ContDiffAt ℝ (n+1:ℕ) A (rayPoint k l T s) ∧
    ∀ᶠ z in 𝓝 (rayPoint k l T s), Section.label b c (atLimit a k) z = l+off k l z*A z

lemma along_c (b : Chart K n) (c : ℝ) (h : Ray a k l) (ht : Regular k T) (s : ℝ) :
    ContinuousAt (along b c a k l T) s :=
  (Section.normal_c b c _ (ray_left h ht s)).continuousAt.comp
    (f := fun t => (atLimit a k,rayPoint k l T t))
    (continuousAt_const.prodMk (ray_deriv h T s).continuousAt)

lemma along_stop (b : Chart K n) (c : ℝ) (h : Ray a k l) (ht : Regular k T) :
    along b c a k l T (stop k l T) = 0 := by
  rw [along,ray_stop h ht,Section.normal_formula]
  simp [verticalScale,line]

lemma cuts_with {P : Plane → Prop} (hP : ∀ᶠ z in 𝓝 (line k l 0), P z)
    (h : Ray a k l) (ht : Regular k T)
    (he : Section.near b c (atLimit a k) (line k l 0)) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ s, Cut b c v a k l T s ∧ P (rayPoint k l T s) := by
  let S := stop k l T
  let f := along b c a k l T
  have hS : 0 < S := mul_pos h.pos ht.E_pos
  obtain ⟨A,hA⟩ := Section.offset_factor b h he
  have h₀ : Tendsto (rayPoint k l T) (𝓝 S) (𝓝 (line k l 0)) := by
    rw [← ray_stop h ht];exact (ray_deriv h T S).continuousAt
  have h₁ := h₀.eventually (eventually_eventually_nhds.mpr hA)
  have h₂ := (tendsto_const_nhds (x := atLimit a k) |>.prodMk_nhds h₀).eventually
    (eventually_eventually_nhds.mpr he)
  obtain ⟨r,hr,hi⟩ := (nhds_basis_Icc_pos S).eventually_iff.mp
    ((lt_mem_nhds hS).and (h₂.and (h₁.and (h₀.eventually hP))))
  let u := S-r
  have hu : u < S := sub_lt_self _ hr
  have hh := hi (show u ∈ Icc (S-r) (S+r) from ⟨le_rfl,by linarith⟩)
  have hp : 0 < f u := (along_slope h ht hu hh.2.1).1
  have hc : ContinuousOn f (Icc u S) := fun t _ => (along_c b c h ht t).continuousWithinAt
  have hz : f S = 0 := along_stop b c h ht
  filter_upwards [Ioo_mem_nhdsGT hp] with v hv
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hu.le hc
    (show v ∈ Icc (f S) (f u) from ⟨hz.trans_le hv.1.le,hv.2.le⟩)
  have hsS := hs.2.lt_of_ne (fun eq => hv.1.ne (hz.symm.trans ((congrArg f eq.symm).trans hs')))
  obtain ⟨hp',hn,ha,hP'⟩ := hi (show s ∈ Icc (S-r) (S+r) from ⟨hs.1,by linarith [hs.2]⟩)
  refine ⟨s,⟨h,ht,⟨hp',hsS⟩,hs',hn,A,ha.self_of_nhds.1,ha.self_of_nhds.2.1,?_⟩,hP'⟩
  filter_upwards [ha,continuousAt_snd.eventually (lt_mem_nhds (ray_height h ht hsS))] with z h₁ h₂
  exact h₁.2.2 h₂

lemma cuts (h : Ray a k l) (ht : Regular k T)
    (he : Section.near b c (atLimit a k) (line k l 0)) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ s, Cut b c v a k l T s :=
  (cuts_with (P := fun _ => True) (Eventually.of_forall fun _ => trivial) h ht he).mono
    fun _ hv => ⟨_,hv.choose_spec.1⟩

end CrossZero.UpperArc.Bridge
