module

public import CrossZero.CornerAbsorb

@[expose] public section

/-! Use the nonzero linear coefficient in the right endpoint.
All four scalars stay fixed along a physical interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}
variable {ι : Type*} {F : Filter ι} {Y : ι → Data}
open Peak (signedPart signedPart_t signedPart_mul)

theorem solve (ht : Controlled F c G₀ A₀ Y) :
    ∃ M : ι → Mix, Tendsto M F (𝓝 unitMix) ∧ ∀ᶠ i in F, h.Solves (Y i) (M i) := by
  obtain ⟨d,e,hd,he,hh⟩ := absorb h.scale ht
  obtain ⟨hs,hg,hr⟩ := h.R_affine.smooth G₀ A₀
  let L := fun i => lin h.R₀ (Y i) + d i*divide h.R₀ (Y i)
  let Q := fun i => quad h.R₀ (Y i) + e i*divide h.R₀ (Y i)
  have hl := hs.continuousAt.tendsto.comp ht.1
  have hq := hg.continuousAt.tendsto.comp ht.1
  have ha := hr.continuousAt.tendsto.comp ht.1
  have htL : Tendsto L F (𝓝 1) := by
    simpa only [h.R_affine.lin0,zero_mul,add_zero] using! hl.add (hd.mul ha)
  have htQ : Tendsto Q F (𝓝 1) := by
    simpa only [h.R_affine.quad0,zero_mul,add_zero] using! hq.add (he.mul ha)
  refine ⟨fun i => (d i,e i,(L i)⁻¹,Q i/L i),hd.prodMk_nhds (he.prodMk_nhds
    (Tendsto.prodMk_nhds (by simpa using! htL.inv₀ one_ne_zero)
      (by simpa using! htQ.div htL one_ne_zero))),?_⟩
  filter_upwards [hh,ht.1.eventually (h.R_rest G₀ A₀),ht.2,htL.eventually
    (lt_mem_nhds zero_lt_one)] with i hx hr hp hl
  have heq : h.R₀ (Y i) = (Y i).1.2*L i + (Y i).1.1.2*Q i := by
    conv_lhs => rw [split_axes h.R₀ (Y i),hr hp.1,hx.1]
    unfold L Q
    ring
  refine ⟨hx.1,?_,?_⟩
  · change (Y i).1.2 = h.R₀ (Y i)*(L i)⁻¹ - (Y i).1.1.2*(Q i/L i)
    rw [heq]
    field_simp
    ring
  by_contra! hz
  rw [hz.1,hz.2,zero_mul,add_zero] at heq
  exact hx.2.elim (fun h => h ((mul_eq_zero.mp heq.symm).resolve_right hl.ne'))
    (fun h => h hz.2)

end Pair
end CrossZero.UpperArc.Corner
