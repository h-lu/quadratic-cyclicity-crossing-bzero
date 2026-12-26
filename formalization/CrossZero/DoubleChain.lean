module

public import CrossZero.DoubleFrontInterval

@[expose] public section

/-! Uniform subdivision for local comparisons over a compact
family. The endpoint zero may be outside the physical domain. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+2)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
open Center
open Peak (atTime adjustTime)
variable {h : Patch d b v e} {z : Zoom} {A G : ℝ}
variable {ι : Type*} {F : Filter ι} {X : ι → Data} {P : ι → Params} {H U₀ : ι → ℝ}
  {γ : ℝ} {Z : ι → Zoom}
open Peak (family sampled)
variable (s₀ : Escape F P H U₀ 2 1)

variable {σ : Mode}

lemma subdivision {R : ι → ℝ → ℝ → Prop}
    (ht : ∀ i l r t, R i l r → R i r t → R i l t)
    (hs : ∀ e ∈ Icc 0 V, ∃ ε > 0, ∀ᶠ i in F, ∀ l r,
      e-ε < l → r < e+ε → 0 < l → l ≤ r → r ≤ V → R i l r) :
    ∀ᶠ i in F, ∀ l ∈ Ioc 0 V, R i l V := by
  let D (y : ℝ × ι) (l : ℝ) := 0 < l → ∀ r, l ≤ r → r ≤ V → r < l+y.1 → R y.2 l r
  have he : ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ F, ∀ l ∈ Icc 0 V, D z l := by
    apply Peak.on_segment
    intro t h
    obtain ⟨ε,hε,hh⟩ := hs t h
    filter_upwards [tendsto_fst.eventually (tendsto_snd.eventually hh),
      tendsto_fst.eventually (tendsto_fst.eventually (Ioo_mem_nhdsGT (half_pos hε))),
      tendsto_snd.eventually (Ioo_mem_nhds (sub_lt_self t hε)
        (lt_add_of_pos_right t (half_pos hε)))] with z hz hδ hx hl r h₁ h₂ h₃
    exact hz z.2 r hx.1 (by linarith [hx.2,hδ.2]) hl h₁ h₂
  obtain ⟨δ,hh,hd⟩ := (he.curry.and self_mem_nhdsWithin).exists
  have hp : 0 < δ := hd
  filter_upwards [hh] with i hi l hl
  have hstep (x : ℝ) (hx : x ∈ Ioc 0 V) (y : ℝ) (hy : x ≤ y) (hz : y ≤ V)
      (hs : y ≤ x+δ/2) : R i x y :=
    hi x (Ioc_subset_Icc_self hx) hx.1 y hy hz (by linarith)
  have hn (n : ℕ) (x : ℝ) (hx : x ∈ Ioc 0 V) (hl : V ≤ x+n*(δ/2)) : R i x V := by
    induction n generalizing x with
    | zero => exact hstep x hx V hx.2 le_rfl (by simp at hl;linarith)
    | succ n ih =>
      by_cases h : V ≤ x+δ/2
      · exact hstep x hx V hx.2 le_rfl h
      push Not at h
      apply ht i x (x+δ/2) V (hstep x hx _ (by linarith) h.le le_rfl)
      apply ih _ ⟨by linarith [hx.1],h.le⟩
      push_cast at hl
      linarith
  obtain ⟨n,h⟩ := exists_nat_gt (V/(δ/2))
  exact hn n l hl (by linarith [(div_lt_iff₀ (half_pos hp)).mp h,hl.1])

end CrossZero.UpperArc.Double
