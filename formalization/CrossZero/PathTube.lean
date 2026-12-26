module

public import CrossZero.PathMerger

@[expose] public section

/-! All periodic orbits in one fixed geometric tube are captured.
Conversely all high roots give periodic images in this tube,
uniformly as the path shrinks. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}

variable {M ρ ξ : ℝ}

structure InRange (p : Params) (M ρ ξ : ℝ) : Prop where
  covers : ∀ Γ, IsPeriodicOrbit p.field Γ → InTube H ρ Γ →
    M < Qmax Γ ∧ p.root (Qmax Γ) ∧ Γ = p.rootOrbit (Qmax Γ)
  inside : ∀ y, M < y → p.root y →
    InTube H ρ (p.rootOrbit y) ∧ cycleHausdorffDist (p.rootOrbit y) H < ξ

lemma in_range (hc : 0 < c) (hm : 256 ≤ M) (hξ : 0 < ξ) :
    Uniform (fun r g δ => InRange (params (c*r) g δ) M (captureRadius 64) ξ) := by
  have hρ := captureRadius_pos (M := 64) (by norm_num)
  obtain ⟨L,_,hl⟩ := Params.high_close (lt_min hρ hξ)
  unfold Uniform
  filter_upwards [params_near c (Params.eventually_small.and (Params.high_root.and hl)),
    uniform_finite hc (max M L)] with r h hf g δ hg hd
  obtain ⟨hs,ht,hn⟩ := h g δ hg hd
  let p := params (c*r) g δ
  have high {x} (hx : 64 < x) (hr : p.root x) : max M L < x := by
    by_contra! ho
    exact (hf g δ hg hd x ⟨hx.le,ho⟩).2.ne' hr.2.2
  constructor
  · intro Γ hΓ hi
    obtain ⟨_,Q,hQ,hz,_⟩ := capture (by norm_num : (0:ℝ) ≤ 64) hs hΓ hi
    have hq : 64 < Qmax Γ := hΓ.above_iff.mp ⟨_,hz,by rwa [q_upperTurn]⟩
    have hr := (ht Γ hΓ hq).1
    obtain ⟨hp,he⟩ := hr.orbit (by linarith)
    exact ⟨(le_max_left _ _).trans_lt (high hq hr),hr,hΓ.eq_of_max hp he.symm⟩
  intro y hy hr
  obtain ⟨hγ,he⟩ := hr.orbit (by linarith)
  have hh := hn _ hγ (hγ.above_iff.mpr
    (((le_max_right _ _).trans_lt (high (by linarith) hr)).trans_eq he.symm))
  exact ⟨inTube_of_hausdorffDist_lt nonempty_hemicycle isCompact_hemicycle
    (hγ.nonempty.image _) ((periodicOrbit_isCompact hγ).image continuous_poincareEmbed)
    (lt_min_iff.mp hh).1,(lt_min_iff.mp hh).2⟩

namespace Setup
variable {P : Setup} {A η e i j m : ℝ}

structure Tube (P : Setup) (A η s e M ε r δ i j m ρ ξ : ℝ) : Prop
    extends P.Route A η s e M ε r δ i j m where
  range : ∀ g, |g| ≤ e → InRange (P.family r δ g) M ρ ξ

theorem tubes (P : Setup) :
    ∃ A η s e M ε : ℝ, 0 < e ∧ e ≤ 1/16 ∧ 256 ≤ M ∧ ∀ ξ > 0,
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ δ i j m, P.Tube A η s e M ε r δ i j m (captureRadius 64) ξ := by
  obtain ⟨A,η,s,e,M,ε,he,he',hm,h⟩ := P.routes
  refine ⟨A,η,s,e,M,ε,he,he',hm,fun ξ hξ => ?_⟩
  filter_upwards [h,in_range P.pos hm hξ] with r hr hi
  obtain ⟨δ,i,j,m,b⟩ := hr
  exact ⟨δ,i,j,m,b,fun g hg => hi g δ (hg.trans he') b.chosen'⟩

end Setup
end CrossZero.Transition
