module

public import CrossZero.PeakRestriction

@[expose] public section

/-! Finite upper saddle, all slow scales, including vanishing
asymmetries and all limiting slow obstructions. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {β γ m : ℝ} {U : Ultrafilter ι}


namespace Limit
variable (s : Limit F P h u a)
include s

theorem classify (ha : ∀ᶠ i in F, 0 ≤ (P i).α)
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect)
    (hx : Tendsto (fun i => (h i)^2*x i) F (𝓝 1))
    (ho : ∀ᶠ i in F, x i ≤ u i ∧ ∀ y ∈ Icc (x i) (u i), (P i).openTurn y) :
    ∀ᶠ i in F, (P i).D 1 (x i) = 0 →
      CriticalLast ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  have hB : Tendsto (fun i => (P i).B) F (𝓝 0) := continuousAt_fst.tendsto.comp s.field
  have hb : Tendsto (fun i => (P i).b) F (𝓝 0) := continuousAt_snd.snd.snd.fst.tendsto.comp s.field
  have ht : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i) :=
    ho.mono fun _ hi => ⟨(hi.2 _ (right_mem_Icc.mpr hi.1)).1,
      (hi.2 _ (right_mem_Icc.mpr hi.1)).passes⟩
  apply by_ultra
  intro V hV
  have t := s.lift_to hV (s.height.mono_left hV)
  obtain ⟨L,m,β,γ,q⟩ := Scale.select (U := V) t.small (hb.mono_left hV) (hB.mono_left hV) t.pos
  have hd' := hd.filter_mono hV
  have ht' := ht.filter_mono hV
  have ho' := ho.filter_mono hV
  have hl := ho'.mono fun _ hi => hi.1
  have he := ho'.mono fun _ hi => hi.2
  have hf := hd'.mono fun _ hi => hi.1
  have hg := hd'.mono fun _ hi => hi.2
  have hx' := hx.mono_left hV
  rcases q.nonneg.eq_or_lt with hm|hm
  · have hp := t.dominant_pos q hm.symm ht'
    obtain ⟨h₁,h₂,h₃,h₄⟩ := q.refine_second hm.symm hp
    have h₅ := h₂.mono fun _ hi => hi.1
    rcases physical_ratio t.pos h₅ (ha.filter_mono hV) hf with ⟨hα,_,hβ⟩|⟨hα,hβ⟩
    · exact hl.mp (t.far_comparable h₁ h₂ h₃ h₄ hα hβ hg ht' hx')
    have h₆ : ∀ᶠ i in (V : Filter ι), (P i).B/(Real.sqrt (P i).B)^2 = 1 := by
      filter_upwards [h₂] with i hi
      exact (div_eq_iff (sq_pos_of_pos hi.1).ne').mpr (by rw [one_mul];exact hi.2)
    have h₇ : Tendsto (fun i => (P i).B/(Real.sqrt (P i).B)^2) (V : Filter ι) (𝓝 1) :=
      tendsto_const_nhds.congr' (h₆.mono fun _ hi => hi.symm)
    exact hl.mp (t.dominant_last h₁ h₅ h₃ h₄ h₇ (Or.inr ⟨rfl,rfl,h₆⟩) hα hβ hg hx' he)
  obtain ⟨h₁,h₂⟩ := q.positive hm
  rcases physical_ratio t.pos t.pos (ha.filter_mono hV) hf with ⟨hα,_,hβ⟩|⟨hα,hβ⟩
  · exact hl.mp (t.bounded_comparable h₁ h₂ hα hβ hd' ht' hx')
  have h₃ := t.pos.mono fun _ hi => div_self hi.ne'
  have h₄ : Tendsto (fun i => h i/h i) (V : Filter ι) (𝓝 1) :=
    tendsto_const_nhds.congr' (h₃.mono fun _ hi => hi.symm)
  exact hl.mp (t.dominant_last t.small t.pos h₄ h₁ h₂ (Or.inl ⟨rfl,h₃⟩) hα hβ hg hx' he)

lemma later (hx : ∀ᶠ i in F, u i ≤ x i) (hf : ∀ᶠ i in F, -1 < (P i).k*x i) :
    Limit F P h x a := by
  have ht := tendsto_const_nhds (x := (-1:ℝ)) |>.div s.force (by norm_num)
  rw [div_self (by norm_num : (-1:ℝ) ≠ 0)] at ht
  apply s.lift_to le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' s.height ht
    (hx.mono fun _ hi => mul_le_mul_of_nonneg_left hi (sq_nonneg _)) ?_
  filter_upwards [hf,s.force_negative,s.pos] with i hi hk hp
  rw [Pi.div_apply,le_div_iff_of_neg (div_neg_of_neg_of_pos hk (sq_pos_of_pos hp))]
  convert hi.le using 1
  field_simp

end Limit
end CrossZero.UpperArc.Peak
