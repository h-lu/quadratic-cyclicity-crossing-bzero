module

public import CrossZero.LoopTip

@[expose] public section

/-! The two actual first arrivals at regular roots agree. Passing
to their limits joins the limiting separatrices. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc Saddle
variable {a c h r v t y u g δ s ε ξ Q : ℝ}

variable {p : Params} {F : Filter ℝ} {P : ℝ → Params} {Y : ℝ → ℝ}

def Born (p : Params) (Q : ℝ) (Γ : ℝ → Orbit) (F : Filter ℝ) :=
  ∃ S, Homoclinic p.field (upperTurn p.δ Q) S ∧ IsCompact S ∧ Converges Γ F S

theorem Half.close [NeBot F] (hl : Half p Q P Y F)
    (hr : Half (rev p) Q (rev ∘ P) Y F)
    (hs : UpperSaddle p.field (upperTurn p.δ Q))
    (hg : ∀ᶠ i in F, 1/2 ≤ Y i ∧ (P i).root (Y i)) :
    Born p Q (fun i => (P i).rootOrbit (Y i)) F := by
  obtain ⟨b,S,hb,hS,hc,ht,hL⟩ := hl
  obtain ⟨w,T,hw,hT,hk,hu,hR⟩ := hr
  have hq : q b = q w := by
    apply tendsto_nhds_unique_of_eventuallyEq ht hu
    filter_upwards [hg] with i hi
    exact (sub_eq_zero.mp hi.2.2.2).trans (congrFun (FR_eq _) _)
  have he : Params.reflect w = b := by
    refine Prod.ext (by simp [Params.reflect,hw.1,hb.1]) (add_left_cancel hq.symm)
  have hd : Params.reflect (upperTurn (rev p).δ Q) = upperTurn p.δ Q := by
    simp [Params.reflect,upperTurn,rev,Params.δ,neg_div]
  have hT' := Past.flip hT
  rw [he,hd] at hT'
  refine ⟨_,hS.close hT' hb hs,hc.union (hk.image (by unfold Params.reflect;fun_prop)),?_⟩
  intro ε he'
  filter_upwards [hg,(hL.union hR.flip) _ he'] with i hi hi'
  rw [parts hi.2 hi.1]
  exact hi'

end CrossZero.Transition
