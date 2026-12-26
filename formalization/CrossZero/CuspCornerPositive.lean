module

public import CrossZero.CuspCornerEdge

@[expose] public section

/-! Positivity on at least one side of the moving finite root.
For a bounded lower scale the signed centre expansion is essential. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}
open Peak (atTime)

variable {β γ m : ℝ} {B : Record → Zoom}
open Center

lemma corner_sign_bounded (h : Pair W c v) {F : Filter Record}
    (ht : Tendsto B F (𝓝 (0,bounded 1 0 β γ,0)))
    (hs : ∀ᶠ i in F, Fixed c i (B i)) (hm : ∀ᶠ i in F, (B i).2.1.m = 1) :
    ∀ᶠ i in F, (B i).2.1.k < 0 → 0 < h.edgeValue (B i) ∨ 0 < h.ρ (B i) := by
  obtain ⟨X,hx,he⟩ := fixed_center h.scale ht hs hm
  rw [_root_.sub_zero] at hx
  have hc : Pair.Controlled F c γ (β+1) X :=
    ⟨hx,he.mono fun _ hi => ⟨hi.2.1,hi.2.2.1⟩⟩
  obtain ⟨Y,hy,hY⟩ := h.solve hc
  have hz : Tendsto (fun i => (Y i,X i)) F (𝓝 (Pair.ref γ (β+1))) := hy.prodMk_nhds hx
  filter_upwards [he,hY,hz.eventually (h.edge_expansion γ (β+1)),
    hz.eventually (h.unit_sign γ (β+1))] with i ⟨hi,hp,_,hg⟩ hh hf hu hk
  rw [← hi] at hk ⊢
  have hk' : Pair.K₀ (X i) < 0 := hk
  rcases lt_or_ge 0 (h.R₀ (X i)) with hr|hr
  · exact Or.inr hr
  have hv := hf hh hp hk'
  rw [Pair.viewZ] at hv
  exact Or.inl (hv.trans_gt (add_pos_of_pos_of_nonneg (mul_pos hg hu.2.1)
    (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (neg_pos.mpr hk').le hr) hu.2.2.le)))

lemma fixed_corner_sign (h : Pair W c v) {F : Filter Record}
    (ht : Tendsto B F (𝓝 (0,((m,1),(0,β),(γ,0)),0)))
    (hs : ∀ᶠ i in F, Fixed c i (B i)) (hm : Modes F B m γ) :
    ∀ᶠ i in F, (B i).2.1.k < 0 → 0 < h.edgeValue (B i) ∨ 0 < h.ρ (B i) := by
  rcases hm with ⟨rfl,hm⟩|⟨rfl,rfl⟩
  · exact corner_sign_bounded h ht hs hm
  let p : Settings := ((0,1),(0,β),(1,0))
  have hp : 0 < h.ρ (0,p,0) := by
    rw [Pair.ρ,Pair.radial,atTime,W.reduced_zero (Nat.succ_pos _)]
    simp [leading,p,Settings.flip,Settings.m,Settings.g]
  exact (ht.eventually ((h.ρ_c (p := p) rfl rfl rfl).continuousAt.eventually
    (lt_mem_nhds hp))).mono fun _ hi _ => Or.inr hi

end CrossZero.Cusp
