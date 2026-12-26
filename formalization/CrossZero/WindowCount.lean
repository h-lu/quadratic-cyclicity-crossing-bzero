module

public import CrossZero.WindowReflect

@[expose] public section

/-! The full product window, including arbitrarily close approach to
the finite upper saddle. The count uses true return multiplicities. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Saddle

lemma Control.small {p : Params} {R : ℝ} (h : Control 1 p R) (hr : 256 < R)
    (hx : p.root R) : 2*|p.δ| ≤ p.phaseDefect := by
  have he : inverse R < 1/2 := by
    rw [inverse,one_div]
    apply (inv_lt_inv₀ (Real.sqrt_pos_of_pos (by linarith : 0 < R)) (by norm_num)).mpr
    exact (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 2)).mpr (by linarith)
  have hp : 0 ≤ p.phaseDefect := by unfold Params.phaseDefect;positivity
  have ht := h.2 hx
  rw [pow_one] at ht
  linarith [mul_le_mul_of_nonneg_right he.le hp]

theorem window_mass (C : ℝ) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), ∀ s : Finset ℝ,
      (∀ Q ∈ s, M < Q ∧ Window C p Q ∧ p.root Q ∧ IsolatedZero p.f Q) →
      ∑ Q ∈ s, zeroOrder p.f Q ≤ 3 := by
  obtain ⟨M,hM,ho⟩ := window_rule C
  obtain ⟨m,_,he⟩ := uniform_control C 1
  refine ⟨max M m,hM.trans (le_max_left ..),?_⟩
  filter_upwards [ho,rev_origin.eventually ho,he,Params.phase_positive,Params.high_counted_rolle]
    with p hp hp' hu hf hr s hs
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  have hq : ∀ x ∈ s, 256 < x := fun x hx =>
    hM.trans_lt ((le_max_left ..).trans_lt (hs _ hx).1)
  obtain ⟨a,ha,b,hb,hab,_,ht,u,hz,hc⟩ :=
    hr 1 one_ne_zero s h fun x hx => ⟨hq _ hx,(hs _ hx).2.2.1⟩
  obtain ⟨hr',hv,hx,hi⟩ := hs _ hb
  have hd : SmallDrift p := ⟨hf b (by linarith [hq b hb]) hx hi,
    (hu b ((le_max_right ..).trans_lt hr') hv hx.1).small (hq b hb) hx⟩
  have hh := hp.either hp' hM hd ⟨hab,ht⟩ ((le_max_left ..).trans_lt (hs _ ha).1) hv u hz
  exact hc.trans ((add_le_add_left hh _).trans (by norm_num))

theorem window_tube (C : ℝ) :
    ∃ ρ > 0, ∀ᶠ p in 𝓝 (0:Params),
      cycleMultiplicityIn p.field (fun Γ => InTube H ρ Γ ∧ Window C p (Qmax Γ)) ≤ 3 := by
  classical
  obtain ⟨M,hM,h⟩ := window_mass C
  have hM' : 0 ≤ M := by linarith
  refine ⟨captureRadius M,captureRadius_pos hM',?_⟩
  filter_upwards [h,Params.eventually_small,Params.high_multiplicity] with p hc hs hm
  unfold cycleMultiplicityIn
  refine iSup_le fun s => iSup_le fun ht => ?_
  have hp (Γ) (hΓ : Γ ∈ s) : M < Qmax Γ := by
    obtain ⟨_,Q,hQ,hz,_⟩ := capture hM' hs (ht Γ hΓ).1.1 (ht Γ hΓ).2.1
    exact (ht Γ hΓ).1.1.above_iff.mp ⟨_,hz,by rwa [q_upperTurn]⟩
  have he (Γ) (hΓ : Γ ∈ s) := hm Γ (ht Γ hΓ).1.1 (by linarith [hp Γ hΓ])
  have hi : InjOn Qmax (↑s : Set Orbit) :=
    fun Γ hΓ Γ' hΓ' e => (ht Γ hΓ).1.1.eq_of_max (ht Γ' hΓ').1.1 e
  have hu := hc (s.image Qmax) (by
    intro Q hQ
    obtain ⟨Γ,hΓ,rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨hp _ hΓ,(ht _ hΓ).2.2,(he _ hΓ).1,(he _ hΓ).2.2.2.1.mp (ht _ hΓ).1⟩)
  rw [Finset.sum_image hi] at hu
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun Γ hΓ => (he _ hΓ).2.2.1)) hu

end CrossZero.UpperArc
