module

public import CrossZero.PathNesting

@[expose] public section

/-! A compact planar limit stays away from the equator. These are the
two consequences of spherical convergence used at the birth parameter. -/
noncomputable section
open Filter Set Topology
namespace CrossZero.Transition
variable {p : Params} {Γ Λ : Orbit} {F : ℝ → Params} {L M U : ℝ → Orbit} {D S : Orbit}
    {z : Plane} {i j e ρ ξ h δ B : ℝ}
open Metric Saddle
variable {J : Filter ℝ} {x y : Plane} {K : Orbit}

lemma Converges.subset (h : Converges U J S) (hc : IsCompact S)
    (hk : IsOpen K) (hs : S ⊆ K) : ∀ᶠ t in J, U t ⊆ K := by
  have hi : poincareEmbed '' S ⊆ interior (planeView ⁻¹' K) := by
    rintro _ ⟨w,hw,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    exact (planeView_cont (poincareEmbed_val_2_pos w)).preimage_mem_nhds
      (hk.mem_nhds (by rw [planeView_embed];exact hs hw))
  obtain ⟨a,ha,he⟩ := (hc.image continuous_poincareEmbed).exists_thickening_subset_open
    isOpen_interior hi
  filter_upwards [h a ha] with t ht w hw
  obtain ⟨v,hv,hv'⟩ := ht.1 _ hw
  have hh : poincareEmbed w ∈ thickening a (poincareEmbed '' S) :=
    mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hv,hv'⟩
  simpa only [mem_preimage,planeView_embed] using interior_subset (he hh)

lemma Approaches.meet (h : Approaches L J Γ) (hn : ∀ᶠ t in J, (L t).Nonempty)
    (hx : x ∈ Γ) (hk : K ∈ 𝓝 x) : ∀ᶠ t in J, (K ∩ L t).Nonempty := by
  have hi := planeView_cont (poincareEmbed_val_2_pos x)
  have he : planeView ⁻¹' K ∈ 𝓝 (poincareEmbed x) :=
    hi.preimage_mem_nhds (by rwa [planeView_embed])
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [h.eventually (gt_mem_nhds hd),hn] with t ht hn'
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hn'.image poincareEmbed) ((show Γ.Nonempty from ⟨x,hx⟩).image poincareEmbed)
    (isCompact_univ.isBounded.subset (subset_univ _))
    (isCompact_univ.isBounded.subset (subset_univ _))
  obtain ⟨_,⟨w,hw,rfl⟩,h'⟩ := exists_dist_lt_of_hausdorffDist_lt'
    (mem_image_of_mem _ hx) ht hf
  exact ⟨w,(planeView_embed w) ▸ (show planeView (poincareEmbed w) ∈ K from hb h'),hw⟩

lemma compact_bridge (hc : IsCompact S) (hx : x ∉ S) (hy : y ∈ connectedComponentIn Sᶜ x) :
    ∃ A : Orbit, A ∈ 𝓝 x ∧ y ∈ A ∧ IsCompact A ∧ IsPreconnected A ∧ S ⊆ Aᶜ := by
  have ho := hc.isClosed.isOpen_compl
  have h₀ : x ∈ connectedComponentIn Sᶜ x := mem_connectedComponentIn hx
  have ht : IsConnected (connectedComponentIn Sᶜ x) :=
    ⟨⟨_,h₀⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨γ,hγ⟩ := (ho.connectedComponentIn.isConnected_iff_isPathConnected.mp ht).joinedIn
    x h₀ y hy
  obtain ⟨a,ha,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have h₁ : x ∈ range γ := ⟨0,γ.source⟩
  have h₂ : y ∈ range γ := ⟨1,γ.target⟩
  refine ⟨closedBall x a ∪ range γ,mem_of_superset (closedBall_mem_nhds _ ha)
    subset_union_left,Or.inr h₂,(isCompact_closedBall ..).union (isCompact_range γ.continuous),
    IsPreconnected.union x (mem_closedBall_self ha.le) h₁
      (convex_closedBall ..).isPreconnected (isPreconnected_range γ.continuous),?_⟩
  intro w hw hw'
  rcases hw' with hh|⟨t,rfl⟩
  · exact he hh hw
  exact connectedComponentIn_subset _ _ (hγ t) hw

end CrossZero.Transition
