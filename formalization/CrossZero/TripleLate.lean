module

public import CrossZero.TripleCornerLate

@[expose] public section

/-! The final decreasing interval exists in every sufficiently
small selected field on either three-cycle row. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

theorem options (hp : Tendsto P (U : Filter ι) (𝓝 0))
    (hr : ∀ᶠ i in (U : Filter ι), Pick K d (P i)) :
    ScaleData (U : Filter ι) P (alphaOf P) K d 1 0 ∨
      ∃ h a, ScaleData (U : Filter ι) P h K d a (-1) := by
  have ha := hr.mono fun _ hi => hi.pos
  let Y i := (P i).k/(P i).α^2
  by_cases hh : ∀ t < 0, ∀ᶠ i in (U : Filter ι), t < Y i
  · refine Or.inl ⟨hp,hp.snd_nhds.snd_nhds.fst_nhds,ha,
      tendsto_const_nhds.congr' (ha.mono fun _ hi => (div_self hi.ne').symm),
      tendsto_order.mpr ⟨hh,fun t ht => ?_⟩,hr⟩
    filter_upwards [hr,hp.eventually (narrow ht)] with i hi hn
    exact (div_lt_iff₀ (sq_pos_of_pos hi.pos)).mpr (hn hi.toRow)
  push Not at hh
  obtain ⟨t,ht,hh⟩ := hh
  have hl : ∀ᶠ i in (U : Filter ι), Y i ≤ t := hh
  let h i := Real.sqrt (-(P i).k)
  have he : ∀ᶠ i in (U : Filter ι), 0 < h i ∧ h i^2 = -(P i).k ∧
      (P i).α/(h i) ∈ Icc (0:ℝ) (Real.sqrt (1/(-t))) := by
    filter_upwards [hl,ha] with i hi hx
    have hi' := (div_le_iff₀ (sq_pos_of_pos hx)).mp hi
    have hk := neg_pos.mpr (hi'.trans_lt (mul_neg_of_neg_of_pos ht (sq_pos_of_pos hx)))
    have hh' : 0 < h i := Real.sqrt_pos_of_pos hk
    have he' : (h i)^2 = -(P i).k := Real.sq_sqrt hk.le
    refine ⟨hh',he', (div_pos hx hh').le,?_⟩
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,he',div_le_div_iff₀ hk (neg_pos.mpr ht)]
    linarith
  have hk : Tendsto (fun i => (P i).k) (U : Filter ι) (𝓝 0) := hp.snd_nhds.fst_nhds
  have ht' : Tendsto h (U : Filter ι) (𝓝 0) := by simpa using hk.neg.sqrt
  obtain ⟨a,_,hu⟩ := ultra_limit (f := fun i => (P i).α/h i) isCompact_Icc
    (he.mono fun _ hi => hi.2.2)
  refine Or.inr ⟨h,a,hp,ht',he.mono fun _ hi => hi.1,hu,?_,hr⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with i hi
  rw [eq_div_iff (sq_pos_of_pos hi.1).ne',hi.2.1,neg_one_mul,neg_neg]

theorem late (K d R : ℝ) :
    ∀ᶠ p in 𝓝 (0:Params), Pick K d p → HighOpen p R → Late p R := by
  suffices ∀ᶠ p in 𝓝 (0:Params), Pick K d p ∧ HighOpen p R → Late p R from
    this.mono fun _ hi hp ho => hi ⟨hp,ho⟩
  apply by_ultra_on
  intro U hU hh
  have ho := hh.mono fun _ hi => hi.2
  rcases options (tendsto_id.mono_left hU) (hh.mono fun _ hi => hi.1) with h|⟨h,a,t⟩
  · exact corner_late h ho
  exact peak_late t ho

theorem high (K d : ℝ) :
    ∃ M : ℝ, ∀ᶠ p in 𝓝 (0:Params), Pick K d p → HighOpen p M := by
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp (high_open K d)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  refine ⟨m,?_⟩
  filter_upwards [hS] with p hp he Q hQ hr
  exact hs (a := (p,Q)) ⟨hp,hm _ hQ⟩ ⟨he,hr⟩

end CrossZero.Realization
