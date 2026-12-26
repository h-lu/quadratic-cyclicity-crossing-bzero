module

public import CrossZero.LoopPair

@[expose] public section

/-! The outer branch approaches the two limiting separatrices at
the negative threshold. This is a two-sided statement on the whole
image, including the saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc Saddle
variable {a c h r v t y u g δ s ε ξ Q : ℝ}

namespace Setup
variable {P : Setup} {A η e i j m M ρ : ℝ}

namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

theorem birth_orbit (hp : ∀ g, |g| ≤ e → P.Prepared r g δ) :
    Born (P.family r δ i) (P.height r δ i 0)
      (P.images r δ (P.high m r δ)) (𝓝[>] i) := by
  let t := P.distanceOf r δ (P.high m r δ)
  have hi := hp i b.left_bound
  have hg := eventually_mem_set.mpr (Ioo_mem_nhdsGT b.order)
  have hs : Tendsto (fun g => setting r g δ) (𝓝[>] i) (𝓝 (setting r i δ)) :=
    (setting_c r δ).continuousWithinAt
  have ht : ∀ᶠ g in 𝓝[>] i, 0 < t g := hg.mono fun g h => (b.birth_shot h).1.1
  have hl := hi.both.1 (hs.prodMk_nhds b.birth_limit.1) ht
  have hr := hi.both.2 ((((Settings.flip_c (n := 1)).continuous.tendsto _).comp hs).prodMk_nhds
    b.birth_limit.1) ht
  rw [P.setting_actual,setting_m] at hl
  rw [Settings.flip_actual,P.setting_actual,Settings.flip_m,setting_m,hi.reflected] at hr
  apply Half.close (P := P.family r δ) (Y := P.high m r δ) _ _ hi.saddle
  · filter_upwards [hg] with g h
    exact ⟨(b.high_spec h).2.1.le,(b.high_spec h).2.root⟩
  · rw [P.height_zero]
    exact hl.congr (Eventually.of_forall (fun _ => P.setting_actual _ _ _)) (by
      filter_upwards [hg] with g h
      rw [Peak.Frame.heightAt,setting_m]
      exact (P.height_eq r δ g (t g)).symm.trans (b.birth_shot h).2.1)
  rw [P.height_zero]
  exact hr.congr (Eventually.of_forall (fun g => (Settings.flip_actual _ _).trans
    (congrArg rev (P.setting_actual r g δ)))) (by
      filter_upwards [hg] with g h
      exact (height_right (hp g (b.central h)) (t g)).trans (b.birth_shot h).2.1)

end Route
end Setup
end CrossZero.Transition
