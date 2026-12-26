module

public import CrossZero.ImplicitRoots

@[expose] public section

/-! A common parameter can be chosen so as to obtain simple roots
simultaneously in a finite collection of sign-changing intervals. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.ImplicitRoots

variable {F : Family} {x y l r : ℝ}

def Good (F : Family) (l r y : ℝ) : Prop :=
  ∀ t ∈ Icc l r, ∀ᶠ v in 𝓝 (t,y), Smooth F v ∧ dy F v ≠ 0

lemma Good.smooth (h : Good F l r y) (t) (ht : t ∈ Icc l r) : Smooth F (t,y) :=
  (h t ht).self_of_nhds.1

lemma Good.eventually (h : Good F l r y) : ∀ᶠ y' in 𝓝 y, Good F l r y' := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hc : Tendsto (fun v : ℝ × ℝ => (v.2,v.1)) (𝓝 (y,t)) (𝓝 (t,y)) :=
    continuousAt_snd.prodMk_nhds continuousAt_fst
  exact hc.eventually (eventually_eventually_nhds.mpr (h _ ht))

lemma first_root {f : ℝ → ℝ} (hl : l < r) (hc : ContinuousOn f (Icc l r))
    (hz : f l * f r < 0) :
    ∃ x ∈ Ioo l r, f x = 0 ∧ ∀ u ∈ Ioo l x, f u ≠ 0 := by
  have hr : (0:ℝ) ∈ f '' Icc l r := by
    rcases mul_neg_iff.mp hz with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact intermediate_value_Icc' hl.le hc ⟨hb.le,ha.le⟩
    exact intermediate_value_Icc hl.le hc ⟨ha.le,hb.le⟩
  obtain ⟨z,hz',he⟩ := hr
  have hK : IsCompact (Icc l r ∩ f ⁻¹' ({0} : Set ℝ)) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨x,⟨hx,he'⟩,hm⟩ := hK.exists_isLeast ⟨z,hz',he⟩
  change f x = 0 at he'
  have hxl := hx.1.lt_of_ne (by intro e; rw [e,he',zero_mul] at hz; exact lt_irrefl _ hz)
  have hxr := hx.2.lt_of_ne (by intro e; rw [← e,he',mul_zero] at hz; exact lt_irrefl _ hz)
  exact ⟨x,⟨hxl,hxr⟩,he',fun u hu he'' => hu.2.not_ge
    (hm ⟨⟨hu.1.le,hu.2.le.trans hx.2⟩,he''⟩)⟩

lemma simple_frequently (hl : l < r) (h : Good F l r y) (hz : F (l,y)*F (r,y) < 0) :
    ∃ᶠ b in 𝓝 y, Simple F l r b := by
  have hc : ContinuousOn (fun t => F (t,y)) (Icc l r) :=
    fun t ht => (h.smooth t ht).xderiv.continuousAt.continuousWithinAt
  obtain ⟨x,hx,he,hn⟩ := first_root hl hc hz
  have h₀ := h x (Ioo_subset_Icc_self hx)
  obtain ⟨hf,hd⟩ := h₀.self_of_nhds
  obtain ⟨τ,hτ,hs,heτ,_⟩ := implicit_time hf he hf.yderiv hd
  have ht : Tendsto τ (𝓝 x) (𝓝 y) := by rw [← hτ]; exact hs.continuousAt
  by_contra hc'
  have hbad := not_frequently.mp hc'
  have hh : ∀ᶠ t in 𝓝 x, Smooth F (t,τ t) ∧ dy F (t,τ t) ≠ 0 ∧ dx F (t,τ t) = 0 := by
    filter_upwards [(tendsto_id.prodMk_nhds ht).eventually h₀,
      Ioo_mem_nhds hx.1 hx.2,ht.eventually hbad,heτ] with t h₁ h₂ h₃ h₄
    exact ⟨h₁.1,h₁.2,not_ne_iff.mp fun h₅ => h₃ ⟨t,h₂,h₄,h₅⟩⟩
  obtain ⟨u,hu,hu',hu''⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx.1)).and
    (((graph_constant hs hh heτ).and heτ).filter_mono nhdsWithin_le_nhds)).exists
  rw [hu',hτ] at hu''
  exact hn u hu hu''

theorem choose_simple {ι : Type} (s : Finset ι) (L R : ι → ℝ)
    (h : ∀ i ∈ s, L i < R i ∧ Good F (L i) (R i) y ∧ F (L i,y)*F (R i,y) < 0) :
    ∃ᶠ z in 𝓝 y, ∀ i ∈ s, Simple F (L i) (R i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Eventually.of_forall (by simp)).frequently
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := h j (Finset.mem_insert.mpr (.inr hj))
    obtain ⟨hl,hg,hz⟩ := h i (Finset.mem_insert_self _ _)
    have hc : ContinuousAt (fun z => F (L i,z)*F (R i,z)) y :=
      (hg.smooth _ (left_mem_Icc.mpr hl.le)).yderiv.continuousAt.mul
        (hg.smooth _ (right_mem_Icc.mpr hl.le)).yderiv.continuousAt
    have hgood : ∀ᶠ b in 𝓝 y, ∀ j ∈ s, Good F (L j) (R j) b :=
      (eventually_all_finset s).mpr (fun j hj => (hs j hj).2.1.eventually)
    refine frequently_iff.mpr ?_
    intro U hU
    obtain ⟨b,hb,hb',hu,hg',hz'⟩ := ((ih hs).and_eventually (hgood.and
      ((eventually_eventually_nhds.mpr hU).and (hg.eventually.and
        (hc.eventually (gt_mem_nhds hz)))))).exists
    have hprev : ∀ᶠ z in 𝓝 b, ∀ j ∈ s, Simple F (L j) (R j) z :=
      (eventually_all_finset s).mpr fun j hj => (hb j hj).persists (hb' j hj).smooth
    obtain ⟨z,hz₁,hz₂,hz₃⟩ := ((simple_frequently hl hg' hz').and_eventually
      (hprev.and (eventually_mem_set.mpr hu))).exists
    exact ⟨z,hz₃,by simpa only [Finset.forall_mem_insert] using And.intro hz₁ hz₂⟩

end CrossZero.ImplicitRoots
