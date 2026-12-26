module

public import CrossZero.EscapeOuter

@[expose] public section

/-! At a nonnegative tilt at least comparable to the normalized
slow coefficient, the orientation is strict even away from zeros. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
variable {ρ : ι → ℝ} {j r : ℝ}

open Peak (atTime family untwist tiltOf)
open Equator (ray)
namespace Escape
variable (s : Escape F P h u a 1) (q : FarScale F P h L β)
include s q

lemma end_ray (c : ℝ)
    (h₁ : Tendsto (fun i => (P i).α/h i/ρ i) F (𝓝 j))
    (h₂ : Tendsto (fun i => (P i).b/L i/ρ i) F (𝓝 r))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect) :
    Tendsto (fun i => untwist (endZ c L h P u i) (ρ i)) F (𝓝 (ray j r)) :=
  Equator.ray_t (a := a) (G := β) (s.end_lim c q) h₁ h₂
    (s.drift_ratio q.small q.pos h₁ h₂ hd)

theorem equator_comparable (ha : |a| < 2) (hα : ∀ᶠ i in F, 0 < (P i).α)
    (hr : Tendsto (fun i => (P i).b/L i/tiltOf P h i) F (𝓝 r))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hv : ∀ᶠ i in F, (P i).passes (u i)) :
    ∀ᶠ i in F, (P i).directed (u i) := by
  obtain ⟨M,_,b,w,he⟩ := Equator.pair ha 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,f,g,hm⟩ := hc.2.exists
  have hp : ∀ᶠ i in F, 0 < tiltOf P h i := (hα.and s.pos).mono fun _ hi => div_pos hi.1 hi.2
  have h₁ : Tendsto (fun i => (P i).α/h i/tiltOf P h i) F (𝓝 1) :=
    tendsto_const_nhds.congr' (hp.mono fun _ hi => (div_self hi.ne').symm)
  have ht := Equator.relative_H f g ha hm (s.end_ray q c h₁ hr hd) s.tilt
    (hp.mono fun _ hi => hi.ne')
  have hs := (s.end_lim c q).eventually
    (Equator.sign f g (p := Equator.large a β) rfl rfl rfl)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < 0)),hs,hp,
    s.end_laws f.station.exit.scale q,s.equator_opens ha,hv,s.far_phase zero_le_one q,
    hα] with i hi hh hti hz ho hv' hB hα'
  obtain ⟨h₂,h₃,_,h₄,h₅,h₆⟩ := hz
  have h₇ := hh h₂ (mul_pos h₂ h₃) h₄
  rw [h₅,h₆] at h₇
  obtain ⟨e,he',heq⟩ := h₇ (ho.mp hv')
  rw [Params.directed,Params.signedPhase,heq]
  exact mul_neg_of_pos_of_neg (mul_pos hα' (sub_pos.mpr hB))
    (mul_neg_of_pos_of_neg he' (by simpa only [zero_mul] using (div_lt_iff₀ hti).mp hi))

end Escape
end CrossZero.UpperArc
