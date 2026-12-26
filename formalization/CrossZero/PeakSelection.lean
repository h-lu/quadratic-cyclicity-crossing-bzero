module

public import CrossZero.PeakLast
public import CrossZero.PeakBounded

@[expose] public section

/-! Separate comparable and dominant asymmetries without imposing
a nonzero limiting parameter. -/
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


lemma select_ratio {Y R : ι → ℝ} (hY : ∀ᶠ i in (U : Filter ι), 0 ≤ Y i)
    (h : ∀ᶠ i in (U : Filter ι), Y i = 0 → R i ≠ 0) :
    ((∀ᶠ i in (U : Filter ι), 0 < Y i) ∧
      ∃ d, Tendsto (fun i => R i/Y i) (U : Filter ι) (𝓝 d)) ∨
    ((∀ᶠ i in (U : Filter ι), R i ≠ 0) ∧
      Tendsto (fun i => Y i/R i) (U : Filter ι) (𝓝 0)) := by
  let L (i : ι) := Y i + |R i|
  have hp : ∀ᶠ i in (U : Filter ι), 0 < L i := by
    filter_upwards [hY,h] with i hi hh
    rcases hi.eq_or_lt with he|he
    · exact add_pos_of_nonneg_of_pos hi (abs_pos.mpr (hh he.symm))
    exact add_pos_of_pos_of_nonneg he (abs_nonneg _)
  have hu : ∀ᶠ i in (U : Filter ι), Y i/L i ∈ Icc (0:ℝ) 1 :=
    (hY.and hp).mono fun _ hh => ⟨div_nonneg hh.1 hh.2.le,
      (div_le_one hh.2).mpr (le_add_of_nonneg_right (abs_nonneg _))⟩
  have hv : ∀ᶠ i in (U : Filter ι), R i/L i ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [hY,hp] with i hi hh
    apply abs_le.mp
    rw [abs_div,abs_of_pos hh,div_le_one hh]
    exact le_add_of_nonneg_left hi
  obtain ⟨d,hd,h₁⟩ := ultra_limit isCompact_Icc hu
  obtain ⟨e,_,h₂⟩ := ultra_limit isCompact_Icc hv
  rcases hd.1.eq_or_lt with he|he
  · have hh : d+|e| = 1 := by
      apply tendsto_nhds_unique (h₁.add h₂.abs)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp] with i hi
      rw [abs_div,abs_of_pos hi,← add_div]
      exact (div_self hi.ne').symm
    have hn : e ≠ 0 := by intro h₀;rw [← he,h₀,abs_zero] at hh;norm_num at hh
    have hf := h₁.div h₂ hn
    rw [← he,zero_div] at hf
    exact Or.inr ⟨(h₂.eventually (eventually_ne_nhds hn)).mono fun _ hi =>
      left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using hi : _ * _ ≠ (0:ℝ)),
      hf.congr' (hp.mono fun _ hi => div_div_div_cancel_right₀ hi.ne' _ _)⟩
  exact Or.inl ⟨((h₁.eventually (lt_mem_nhds he)).and hp).mono fun _ hi =>
    (div_pos_iff_of_pos_right hi.2).mp hi.1,_,(h₂.div h₁ he.ne').congr'
      (hp.mono fun _ hi => div_div_div_cancel_right₀ hi.ne' _ _)⟩

theorem physical_ratio (hh : ∀ᶠ i in (U : Filter ι), 0 < h i)
    (hl : ∀ᶠ i in (U : Filter ι), 0 < L i)
    (ha : ∀ᶠ i in (U : Filter ι), 0 ≤ (P i).α)
    (hp : ∀ᶠ i in (U : Filter ι), 0 < (P i).phaseDefect) :
    ((∀ᶠ i in (U : Filter ι), 0 < (P i).α) ∧
      ∃ d, Tendsto (fun i => (P i).b/L i/tiltOf P h i) (U : Filter ι) (𝓝 d)) ∨
    ((∀ᶠ i in (U : Filter ι), (P i).b/L i ≠ 0) ∧
      Tendsto (fun i => (P i).α/h i/((P i).b/L i)) (U : Filter ι) (𝓝 0)) := by
  have hY : ∀ᶠ i in (U : Filter ι), 0 ≤ tiltOf P h i :=
    (ha.and hh).mono fun _ hi => div_nonneg hi.1 hi.2.le
  have he : ∀ᶠ i in (U : Filter ι), tiltOf P h i = 0 → (P i).b/L i ≠ 0 := by
    filter_upwards [hh,hl,hp] with i hi hj hk he hf
    have h₁ := (div_eq_zero_iff.mp he).resolve_right hi.ne'
    have h₂ := (div_eq_zero_iff.mp hf).resolve_right hj.ne'
    simp [Params.phaseDefect,h₁,h₂] at hk
  exact (select_ratio hY he).imp_left fun h' => ⟨(h'.1.and hh).mono
    (fun _ hi => (div_pos_iff_of_pos_right hi.2).mp hi.1),h'.2⟩

end CrossZero.UpperArc.Peak
