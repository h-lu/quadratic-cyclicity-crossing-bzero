module

public import CrossZero.SaddleMatching

@[expose] public section

/-! Three compact signs for the first variation, prescribed
simultaneously with the terminal sign at the upper saddle. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Melnikov

theorem three_tests {M : ℝ} (hM : 64 ≤ M) :
    ∃ K D L R : ℝ, M < L ∧ L < R ∧ 0 < D ∧
      ∀ S : ℝ, R ≤ S → J S K 0 M ≤ -(1/1024) ∧ 1/1024 ≤ J S K D L ∧
        J S K D R ≤ -(1/1024) := by
  let K := M^2+1
  have hK : 1 ≤ K := by unfold K; linarith [sq_nonneg M]
  obtain ⟨L,hL⟩ := exists_gt (max M (2048*(K+2)))
  have h₁ := (le_max_left _ _).trans_lt hL
  have h₂ := (le_max_right _ _).trans_lt hL
  have hl := hM.trans h₁.le
  obtain ⟨R,hr,hs⟩ := ((eventually_gt_atTop L).and (high_negative (floor_pos L))).exists
  refine ⟨K,floorQ L,L,R,h₁,hr,floor_pos _,fun S hS => ?_⟩
  have hp : 0 < S := by linarith
  have hu := (h₁.trans hr).le.trans hS
  have hv := hr.le.trans hS
  have hw := hl.trans hr.le
  rw [J_eq hp,J_eq hp,J_eq hp]
  refine ⟨?_,?_,?_⟩
  · unfold K
    linarith [second_upper hM hu,mass_uniform hM hu]
  · have hh := J_pos hl hv (show 0 ≤ K+1 by linarith) (by linarith) (le_refl (floorQ L))
    rw [J_eq hp] at hh
    linarith [mass_uniform hl hv]
  linarith [hs S hS,mass_uniform hw hS,le_mul_of_one_le_left
    (show 0 ≤ mass S R from (positive_mass hw hS).le) hK]

end CrossZero.Melnikov

namespace CrossZero.Power.Upper

variable {S : Data} {M L R Q K D : ℝ}

def joint (x : ℝ × ℝ) : Mixed.Space := (x.2,Mixed.gap x.1 x.2,0)

lemma joint_limit : Tendsto joint (𝓝 0) (𝓝 0) :=
  Mixed.coords_limit.comp (show Tendsto (fun x : ℝ × ℝ => (x.1,x.2,(0:ℝ))) (𝓝 0) (𝓝 0) from
    (show Continuous (fun x : ℝ × ℝ => (x.1,x.2,(0:ℝ))) by fun_prop).tendsto 0)

lemma line_eq {x : ℝ × ℝ} (hh : ref S = base x) (hg : 0 < Mixed.gain x.2) (K D a : ℝ) :
    Mixed.chart K D ((joint x).1,(joint x).2.1,a) =
      perturb S 1 (dir x.1 x.2 K) (Mixed.gap x.1 x.2 * D) a := by
  obtain ⟨hd,hc⟩ := base_params hh
  simp only [joint,dir,Mixed.chart,perturb,hd,hc,Mixed.gap,sub_add_cancel,
    mul_div_cancel_right₀ _ hg.ne',Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

lemma first_line {x : ℝ × ℝ} (hh : ref S = base x) (hg : 0 < Mixed.gain x.2)
    (hb : Band S Q) (he : ContDiffAt ℝ 2 (Mixed.model K D Q) (joint x)) :
    Mixed.first (Mixed.model K D Q) (joint x) =
      scale S Q * A S 1 (dir x.1 x.2 K) (Mixed.gap x.1 x.2 * D) Q := by
  have hm : (fun a => Mixed.model K D Q ((joint x).1,(joint x).2.1,a)) =
      split S Q 1 (dir x.1 x.2 K) (Mixed.gap x.1 x.2 * D) := by
    funext a
    exact congrArg (fun p : Params => p.f Q) (line_eq hh hg K D a)
  have h := Mixed.first_eq he
  rw [hm] at h
  exact h.unique (split_variation hb 1 _ _)

lemma signed_limit (hQ : 64 ≤ Q) (K D : ℝ) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, Bstar x.2 < x.1 → ∀ S, ref S = base x → Band S Q →
      (0 < Mixed.cross (Mixed.model K D Q) 0 →
        A S 1 (dir x.1 x.2 K) (Mixed.gap x.1 x.2 * D) Q < 0) ∧
      (Mixed.cross (Mixed.model K D Q) 0 < 0 →
        0 < A S 1 (dir x.1 x.2 K) (Mixed.gap x.1 x.2 * D) Q) := by
  let f := Mixed.model K D Q
  have ha : Mixed.Axes f := Mixed.axes hQ K D
  have ht := ha.limit
  have hu : ∀ᶠ z in 𝓝[{x : Mixed.Space | x.2.1 ≠ 0}] 0,
      (0 < Mixed.cross f 0 → 0 < Mixed.first f z/z.2.1) ∧
      (Mixed.cross f 0 < 0 → Mixed.first f z/z.2.1 < 0) := by
    apply Filter.Eventually.and
    · by_cases h : 0 < Mixed.cross f 0
      · exact (ht.eventually (lt_mem_nhds h)).mono fun _ he _ => he
      exact Eventually.of_forall fun _ hp => False.elim (h hp)
    by_cases h : Mixed.cross f 0 < 0
    · exact (ht.eventually (gt_mem_nhds h)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hp => False.elim (h hp)
  have hk : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [joint_limit.eventually ha,joint_limit.eventually (eventually_nhdsWithin_iff.mp hu),
    gap_bounds,hk.eventually Mixed.gain_positive] with x hx he hg hg' hs S hh hb
  have hp : 0 < (joint x).2.1 := (hg hs).2.1
  obtain ⟨h₁,h₂⟩ := he hp.ne'
  unfold f at h₁ h₂
  rw [first_line hh hg' hb hx.1] at h₁ h₂
  exact ⟨fun h => neg_of_mul_pos_right ((div_pos_iff_of_pos_right hp).mp (h₁ h)) (scale_neg hb).le,
    fun h => pos_of_mul_neg_right (by simpa using (div_lt_iff₀ hp).mp (h₂ h)) (scale_neg hb).le⟩

end CrossZero.Power.Upper
