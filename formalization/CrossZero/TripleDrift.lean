module

public import CrossZero.TripleRow

@[expose] public section

/-! No arbitrarily high closing turn can occur at either
nonzero end of the normalized drift interval. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

theorem select (hp : Tendsto P (U : Filter ι) (𝓝 0))
    (hu : Tendsto u (U : Filter ι) atTop)
    (hn : ∀ᶠ i in (U : Filter ι), Row (P i))
    (hr : ∀ᶠ i in (U : Filter ι), (P i).regular (u i)) :
    (∃ C, ∀ᶠ i in (U : Filter ι), Window C (P i) (u i)) ∨
    Escape (U : Filter ι) P (fun i => (P i).α) u 1 0 := by
  have hk (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in (U : Filter ι), (P i).k < ε*(P i).α^2 :=
    hn.mp (hp.eventually (narrow he))
  have hq := hu.eventually (eventually_gt_atTop 0)
  rcases unbounded_or_cap (fun i => (P i).α^2*u i) U with h|⟨T,h⟩
  · have h₁ := hn.mono fun _ hi => hi.pos
    refine Or.inr ⟨hp,hp.snd_nhds.snd_nhds.fst_nhds,h₁,
      tendsto_const_nhds.congr' (h₁.mono fun _ hi => (div_self hi.ne').symm),?_,h⟩
    refine tendsto_order.mpr ⟨fun t ht => ?_,fun t ht => ?_⟩
    · filter_upwards [h₁,hq,high_force hp hu,hr,h.eventually (eventually_gt_atTop (-1/t))]
        with i hi hiq hf hr' hl
      apply (lt_div_iff₀ (pow_pos hi 2)).mpr
      apply lt_of_mul_lt_mul_right _ hiq.le
      rw [mul_assoc,mul_comm t]
      exact ((div_lt_iff_of_neg ht).mp hl).trans (hf hr')
    filter_upwards [h₁,hk t ht] with i hi hi'
    exact (div_lt_iff₀ (pow_pos hi 2)).mpr hi'
  refine Or.inl ⟨max T (Real.sqrt T),?_⟩
  filter_upwards [h,hk 1 one_pos,hq] with i hi hi' hh
  exact Corner.cap hi (by simpa only [one_mul] using hi') hh

lemma small_root (hp : Tendsto P (U : Filter ι) (𝓝 0))
    (hu : Tendsto u (U : Filter ι) atTop)
    (hn : ∀ᶠ i in (U : Filter ι), Row (P i))
    (hr : ∀ᶠ i in (U : Filter ι), (P i).root (u i)) :
    ∃ r : ι → ℝ, Tendsto r (U : Filter ι) (𝓝 0) ∧
      ∀ᶠ i in (U : Filter ι), |(P i).δ| ≤ r i*(P i).phaseDefect := by
  have hh := hr.mono fun _ hi => hi.1
  rcases select hp hu hn hh with ⟨C,he⟩|he
  · refine ⟨_,inverse_small.comp hu,?_⟩
    filter_upwards [(hp.prodMk hu).eventually (windows C 1),he,hr] with i hi hw ho
    simpa only [pow_one,Function.comp_apply] using (hi ⟨hw,ho.1⟩).2 ho
  refine ⟨_,he.small,?_⟩
  filter_upwards [he.corner_drift 1,hr] with i hi ho
  simpa only [pow_one,Function.comp_apply] using hi ho

theorem no_late_root (K d : ℝ) (hd : 0 < d) :
    ∃ M : ℝ, ∀ᶠ p in 𝓝 (0:Params), Pick K d p → |p.δ| = p.signedPhase*d*gain p.k →
      ∀ Q ≥ M, ¬p.root Q := by
  have hh : ∀ᶠ z : Params × ℝ in (𝓝 0) ×ˢ atTop, Pick K d z.1 ∧
      |z.1.δ| = z.1.signedPhase*d*gain z.1.k → ¬z.1.root z.2 := by
    apply by_ultra_on
    intro V hV hn
    by_contra h
    have hr := Ultrafilter.eventually_not.mpr h
    simp only [not_not] at hr
    have hp := tendsto_fst.mono_left hV
    obtain ⟨r,h₁,h₂⟩ := small_root hp (tendsto_snd.mono_left hV)
      (hn.mono fun _ hi => hi.1.toRow) hr
    have hk : Tendsto (fun i : Params × ℝ => i.1.k) (V : Filter _) (𝓝 0) :=
      hp.snd_nhds.fst_nhds
    have hl := (gain_smooth.continuousAt.tendsto.comp hk).const_mul d
    have hu := h₁.mul (((skew_c K).tendsto.comp hk).abs.add_const 1)
    have hs := hu.eventually_lt hl (by rw [zero_mul,gain_zero,mul_one];exact hd)
    obtain ⟨i,⟨hi,he⟩,hj,hq⟩ := (hn.and (h₂.and hs)).exists
    rw [he,hi.phase_eq,mul_assoc,mul_left_comm (r i)] at hj
    exact hq.not_ge ((mul_le_mul_iff_right₀ hi.signed).mp hj)
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp hh
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  refine ⟨m,?_⟩
  filter_upwards [hS] with p hp he hδ Q hQ
  exact hs (a := (p,Q)) ⟨hp,hm _ hQ⟩ ⟨he,hδ⟩

end CrossZero.Realization
