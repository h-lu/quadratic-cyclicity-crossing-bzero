module

public import CrossZero.CornerCuts
public import CrossZero.CutAll
public import CrossZero.CornerReduction

@[expose] public section

/-! A physical prefix and the transfer of the local derivative
test to arbitrary ordered true turns. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)
variable {ε l r β γ : ℝ} {ι : Type*} {F : Filter ι}
  {P : ι → Params} {Z : ι → Zoom} {H U X L : ι → ℝ}
open Escape

def Testing (F : Filter ι) (Z : ι → Zoom) : Prop :=
  ∃ (R : ι → ℝ) (A T : ι → ℝ → ℝ), ∀ᶠ y in Peak.Inside F, h.valid (Peak.sampled Z y) →
    Test ((UpperArc.field c (Z y.1)).D 1) (h.level (Z y.1)) (A y.1) (T y.1)
      (R y.1) (UpperArc.field c (Z y.1)).signedPhase y.2

lemma call [NeBot F] (s : Escape F P H X 1 0) (hz : Peak.Represents F P H c Z)
    (hb : Tendsto (fun i => (P i).b/H i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(H i)^2) F (𝓝 γ))
    (hd : ∀ᶠ i in F, SmallDrift (P i))
    (ho : ∀ᶠ i in F, OpenSpan (P i) (X i) (U i))
    (hx : ∀ᶠ i in F, (P i).D 1 (X i) = 0) (ht : h.Testing F Z) :
    ∀ᶠ i in F, CriticalLast ((P i).D 1) (P i).signedPhase (U i) (X i) := by
  obtain ⟨R,A,T,ht⟩ := ht
  obtain ⟨ε,⟨hk,ht'⟩,hε⟩ := (((h.covered s hz ho).and (all_small ht)).and
    self_mem_nhdsWithin).exists
  obtain ⟨r,⟨hr,hp⟩,hr'⟩ := (((h.present_cuts s hz hε).and (s.corner_cuts ho)).and
    self_mem_nhdsWithin).exists
  obtain ⟨r',hp',hr'₁,hr'₂⟩ := ((s.corner_cuts ho).and (Ioo_mem_nhdsGT hr')).exists
  have hα : ∀ᶠ i in F, 0 ≤ (P i).α := by
    filter_upwards [s.tilt.eventually (lt_mem_nhds one_pos),s.pos] with i ha hp
    exact (((div_pos_iff.mp ha).resolve_right (fun h => h.2.not_ge hp.le)).1).le
  have hreg {r : ℝ} (hr : 0 < r) : Regular 0 (1/r) := ⟨one_div_pos.mpr hr,by simp [base]⟩
  have hc := (s.finite_cut (hreg hr')).general_cut (s.finite_cut (hreg hr'₁))
    (one_div_lt_one_div_of_lt hr'₁ hr'₂) hb hg hp hp' hα (hd.mono fun _ hi => hi.simple)
  filter_upwards [hk,ht',hr,hc,earlier s r,ho,hx] with i hi ht hr hc he ho hx
  obtain ⟨hk,hu,hf⟩ := hi
  obtain ⟨l,hl,y,hy,w,hw,hl',hw',hy'⟩ := hk.connect hu hr he
  rw [← hf,← hl'] at ho ⊢
  rw [← hf,← hw'] at hx
  rw [← hf,← hy'] at hc
  rw [← hw']
  apply (hk.span hl hy ho.right.passes hw hx hc).classify (ρ := R i) (F := A i) (T := T i)
  intro x hx
  exact ht x ⟨(le_max_left ..).trans_lt (hl.1.trans_le hx.1),hx.2.trans_lt hy.2⟩
    (hk.valid hl hy ho.right.passes hx)

end Pair
end CrossZero.UpperArc.Corner
