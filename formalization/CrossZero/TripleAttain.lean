module

public import CrossZero.TripleSimple

@[expose] public section

/-! Attainment on a prescribed projection fibre. The two tests
at fixed heights and the two outer turns all use exactly the
same b and drift, and hence the same quadratic vector field. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

variable {A : Params → Prop} {x : Space} {r : ℝ}

lemma fixed_turn (h : 64 ≤ R) : ∀ᶠ p in 𝓝 (0:Params), p.openTurn R :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (Melnikov.Base.open_zero h).eventually_joint

lemma outer (s : Tests M K r d) :
    ∃ R > r, ∀ᶠ x in 𝓝 (0:Space), 0 < x.2.2 → bound x.1 x.2.1 x.2.2 = 3 →
      ∃ t ∈ Icc (-d) d, OuterSigns (trial K x t) R := by
  obtain ⟨m,hn⟩ := no_late_root K d s.size
  obtain ⟨R,⟨hR,hs⟩,hm⟩ := (s.late.and (eventually_ge_atTop m)).exists
  have he := s.next.trans hR
  have ho := fixed_turn (s.start.trans he.le)
  have hd : -d ≤ d := (neg_nonpos.mpr s.size.le).trans s.size.le
  refine ⟨R,hR,?_⟩
  filter_upwards [trial_data K d,coords_limit.eventually hs,trial_near K d ho,
    trial_near K d (late K d R),trial_near K d (high_near K d s.start),
    trial_near K d hn,gain_near] with x ht hh h₁ h₂ h₃ h₄ hg ha hx
  obtain ⟨hgap,hpick⟩ := ht ha hx
  obtain ⟨hl,hr⟩ := hh ha hgap
  apply choose_outer (trial_c K x) he.le s.size _ hl _ hr (h₁ _ (right_mem_Icc.mpr hd))
  · intro t ht'
    have hp := (hpick t ht').1
    have hi := h₃ t ht' hp
    exact ⟨hi,h₂ t ht' hp (hi.mono he.le).2.2⟩
  have hd' := left_mem_Icc.mpr hd
  obtain ⟨hp,hδ,_⟩ := hpick _ hd'
  have heq : |(trial K x (-d)).δ| = (trial K x (-d)).signedPhase*d*gain (trial K x (-d)).k := by
    rw [hδ,abs_mul,abs_mul,abs_of_pos hp.signed,abs_neg,abs_of_pos s.size,
      abs_of_pos (show 0 < gain (trial K x (-d)).k from hg.2)]
  exact fun Q hQ => h₄ _ hd' hp heq Q (hm.trans hQ)

theorem oriented (L : ℝ) (ha : ∀ᶠ p in 𝓝 (0:Params), A p) :
    ∀ᶠ x in 𝓝 (0:Space), 0 < x.2.2 → bound x.1 x.2.1 x.2.2 = 3 →
      ∃ b δ, A (chosen x b δ) ∧ (chosen x b δ).SimpleShots 3 L := by
  obtain ⟨T,hT,hc⟩ := Transition.budgets one_pos le_rfl
  let M := max T L
  have hm : 64 ≤ M := (by norm_num : (64:ℝ) ≤ 256).trans (hT.trans (le_max_left ..))
  obtain ⟨K,r,d,s⟩ := tests hm
  obtain ⟨R,hR,hx⟩ := outer s
  filter_upwards [hx,coords_limit.eventually s.signs,trial_data K d,trial_near K d ha,
    trial_near K d hc,trial_near K d (high_near K d hm)] with x hi hs ht h₁ h₂ h₃ hp hn
  obtain ⟨t,hu,he⟩ := hi hp hn
  obtain ⟨hg,hv⟩ := ht hp hn
  obtain ⟨hw,_,hz⟩ := hv t hu
  obtain ⟨hl,hr⟩ := hs hp hg t hu
  obtain ⟨Q,hQ,hg'⟩ := four_signs (h₂ t hu hw.pos.le hw.phase)
    (h₃ t hu hw) (le_max_left ..) s.next hR hl hr he
  refine ⟨(trial K x t).b,(trial K x t).δ,?_⟩
  rw [← hz]
  exact And.intro (h₁ t hu) (show (trial K x t).SimpleShots 3 L from
    ⟨Q,hQ,fun i => ⟨(le_max_right T L).trans_lt (hg' i).1,(hg' i).2⟩⟩)

end CrossZero.Realization
