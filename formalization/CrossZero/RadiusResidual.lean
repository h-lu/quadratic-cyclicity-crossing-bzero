module

public import CrossZero.RadiusJets

@[expose] public section

/-! A polynomial residual of order four gives an error of order four
in the original coefficient norm, by local Lipschitz continuity of
the analytic inverse. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius
open Asymptotics

def fieldOf (x : Space) := sym x.1 x.2.1
def jetRadius (j : ℝ → Space) (d : ℝ) := ‖fieldOf (j d) - X_B (-d)‖

lemma fieldOf_smooth {n : ℕ∞ω} : ContDiff ℝ n fieldOf :=
  sym_smooth.comp (f := fun x : Space => (x.1,x.2.1)) (by fun_prop)

lemma residual_order {F G : Space → Space} {j e : ℝ → Space}
    (hc : Continuous F) (hf : F seed = 0) (hg : ContDiffAt ℝ ω G 0)
    (hi : ∀ᶠ x in 𝓝 seed, G (F x) = x) (hj : Tendsto j (𝓝 0) (𝓝 seed))
    (he : Continuous e) (h : ∀ d : ℝ, F (j d) - target d = d^4 • e d) :
    (fun d => ‖fieldOf (G (target d))-X_B (-d)‖ - jetRadius j d) =O[𝓝 0]
      (fun d : ℝ => d^4) := by
  have hs : ContDiffAt ℝ 1 (fun x => fieldOf (G x)) 0 :=
    fieldOf_smooth.contDiffAt.comp _ (hg.of_le (by simp))
  obtain ⟨K,S,hS,hK⟩ := hs.exists_lipschitzOnWith
  have ht : Tendsto (fun d => F (j d)) (𝓝 0) (𝓝 0) := by
    simpa only [hf,Function.comp_def] using (hc.tendsto seed).comp hj
  have hb := (he.norm.tendsto 0).eventually (gt_mem_nhds (lt_add_one ‖e 0‖))
  apply IsBigO.of_bound ((K:ℝ)*(‖e 0‖+1))
  filter_upwards [hj.eventually hi,ht.eventually hS,
    ((target_smooth (j := 1)).continuous.tendsto 0).eventually hS,hb] with d hid h₁ h₂ h₃
  have hh := hK.norm_sub_le h₂ h₁
  rw [hid,norm_sub_rev (target d),h d,norm_smul] at hh
  rw [Real.norm_eq_abs,jetRadius]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_sub_sub_cancel_right]
  refine hh.trans ?_
  calc
    _ ≤ K*(‖d^4‖*(‖e 0‖+1)) := by gcongr
    _ = _ := by ring

lemma fixed_order : (fun d => Rfix d - jetRadius fixedJet d) =O[𝓝 0] (fun d : ℝ => d^4) := by
  have h := residual_order (system_smooth (j := 1)).continuous system_seed back_smooth
    back_system fixedJet_tendsto fixedError_cont fixed_residual
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [back_target] with d hd
  rw [hd,← fix_dist]
  rfl

lemma free_order : (fun d => Rall d - jetRadius freeJet d) =O[𝓝 0] (fun d : ℝ => d^4) := by
  have h := residual_order (full_smooth (j := 1)).continuous full_seed free_smooth
    free_full freeJet_tendsto freeError_cont free_residual
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [free_target] with d hd
  rw [hd.1,← all_dist]
  rfl

end CrossZero.Radius
