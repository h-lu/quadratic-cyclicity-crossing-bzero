module

public import CrossZero.CuspHigh

@[expose] public section

/-! Only the finite upper saddle and the singular corner can support
a triple root. At either end the genuine passages control the bottom scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open UpperArc Realization
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {u h L : ι → ℝ} {a β γ m : ℝ}

structure Batch (F : Filter ι) (P : ι → Params) (u : ι → ℝ) : Prop where
  field : Tendsto P F (𝓝 0)
  height : Tendsto u F atTop
  row : ∀ᶠ i in F, Row (P i)
  triple : ∀ᶠ i in F, Triple (P i) (u i)

namespace Batch
variable (s : Batch F P u)
include s

lemma drift : ∀ᶠ i in F, SmallDrift (P i) := by
  obtain ⟨_,_,he⟩ := oriented_high
  filter_upwards [(s.field.prodMk s.height).eventually he,s.row,s.triple] with i hi hr ht
  exact (hi hr ht).drift

lemma passes : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i) :=
  s.triple.mono fun _ ht => ⟨ht.1.1,ht.1.passes⟩

lemma span : ∀ᶠ i in F, OpenSpan (P i) (u i) (u i) :=
  s.triple.mono fun _ ht => ⟨le_rfl,fun _ hv => (le_antisymm hv.2 hv.1).symm ▸ ht.1⟩

lemma tilt : ∀ᶠ i in F, 0 ≤ (P i).α := s.row.mono fun _ hr => hr.pos.le

lemma no_direction [NeBot F] (hd : ∀ᶠ i in F, (P i).directed (u i)) : False := by
  obtain ⟨i,hi,ht⟩ := (hd.and s.triple).exists
  rw [Params.directed,ht.2.2.2,mul_zero] at hi
  exact hi.false

lemma before : ∃ M, ∀ᶠ i in F, Before M (P i) (u i) := by
  obtain ⟨M,_,he⟩ := oriented_high
  refine ⟨M,?_⟩
  filter_upwards [(s.field.prodMk s.height).eventually he,s.row,s.triple] with i hi hr ht
  exact (hi hr ht).early

end Batch

def alphaScale (P : ι → Params) (i : ι) := (P i).α
def negScale (P : ι → Params) := fun i => Real.sqrt (-(P i).k)

lemma rescale_peak (s : Peak.Limit F P h u a) : Peak.Limit F P (negScale P) u a := by
  have hk : Tendsto (fun i => (P i).k) F (𝓝 0) := s.field.snd_nhds.fst_nhds
  have hs : Tendsto (negScale P) F (𝓝 0) := by
    have hn := hk.neg.sqrt
    rw [neg_zero,Real.sqrt_zero] at hn
    exact hn
  have he : ∀ᶠ i in F, 0 < negScale P i ∧ negScale P i ^ 2 = -(P i).k := by
    filter_upwards [s.force_negative] with i hi
    exact ⟨Real.sqrt_pos_of_pos (neg_pos.mpr hi),Real.sq_sqrt (neg_pos.mpr hi).le⟩
  have ht : Tendsto (fun i => negScale P i/h i) F (𝓝 1) := by
    have h' := s.force.neg.sqrt
    rw [neg_neg,Real.sqrt_one] at h'
    refine h'.congr' ?_
    filter_upwards [s.pos,s.force_negative] with i hi hk'
    simp only [← neg_div,Real.sqrt_div (neg_pos.mpr hk').le,
      Real.sqrt_sq hi.le,negScale]
  refine ⟨s.field,hs,he.mono fun _ hi => hi.1,?_,?_,?_⟩
  · have h' := s.tilt.div ht one_ne_zero
    rw [div_one] at h'
    exact h'.congr' (s.pos.mono fun _ hi => div_div_div_cancel_right₀ hi.ne' _ _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with i hi
    rw [eq_div_iff (sq_pos_of_pos hi.1).ne',hi.2,neg_one_mul,neg_neg]
  have hj := (ht.pow 2).mul s.height
  rw [one_pow,one_mul] at hj
  refine hj.congr' ?_
  filter_upwards [s.pos] with i hi
  simp only [div_pow]
  field_simp

def Endpoint (F : Filter ι) (P : ι → Params) (h u : ι → ℝ) : Prop :=
  (∃ a, Peak.Limit F P h u a) ∨ (h = alphaScale P ∧ Escape F P h u 1 0)

lemma Batch.select (s : Batch (U : Filter ι) P u) :
    (∃ a, Peak.Limit (U : Filter ι) P (negScale P) u a) ∨
    Escape (U : Filter ι) P (alphaScale P) u 1 0 := by
  have hr := s.passes.mono fun _ hi => hi.1
  rcases Corner.select s.field s.height s.tilt hr with h|⟨C,hw⟩|he
  · exfalso
    apply s.no_direction
    filter_upwards [h,s.tilt,s.drift,s.triple] with i hi ha hd ht
    exact hi.2 ht.1.passes ha hd ht.2.2.1
  · rcases Window.select s.field s.height (hw.and hr) with ⟨_,_,g⟩|⟨a,g⟩
    · exact (s.no_direction (g.directed (s.triple.mono fun _ hi =>
        ⟨hi.1.passes,hi.2.2.1⟩) s.tilt s.drift)).elim
    exact Or.inl ⟨a,rescale_peak g⟩
  exact Or.inr he

lemma Batch.endpoints (s : Batch (U : Filter ι) P u) :
    ∃ h, Endpoint (U : Filter ι) P h u := by
  rcases s.select with h|h
  · exact ⟨_,Or.inl h⟩
  exact ⟨_,Or.inr ⟨rfl,h⟩⟩

theorem Batch.bottom (s : Batch (U : Filter ι) P u) (e : Endpoint (U : Filter ι) P h u) :
    (∃ β γ, Tendsto (fun i => (P i).b/h i) (U : Filter ι) (𝓝 β) ∧
      Tendsto (fun i => (P i).B/h i^2) (U : Filter ι) (𝓝 γ)) ∨
      ∃ L β, FarScale (U : Filter ι) P h L β := by
  have hs : Tendsto h (U : Filter ι) (𝓝 0) ∧ ∀ᶠ i in (U : Filter ι), 0 < h i := by
    rcases e with ⟨_,he⟩|⟨_,he⟩ <;> exact ⟨he.small,he.pos⟩
  obtain ⟨L,m,β,γ,q⟩ := Scale.select (U := U) hs.1
    s.field.snd_nhds.snd_nhds.snd_nhds.fst_nhds s.field.fst_nhds hs.2
  rcases q.nonneg.eq_or_lt with hm|hm
  · have hg : 0 < γ := by
      rcases e with ⟨_,he⟩|⟨_,he⟩
      · exact he.dominant_pos q hm.symm s.passes
      obtain ⟨r,hpass,hr⟩ := ((he.corner_cuts s.span).and self_mem_nhdsWithin).exists
      have hf := he.finite_cut (t := r) ⟨one_div_pos.mpr hr,by simp [UpperArc.base]⟩
      exact hf.dominant_pos q hm.symm hpass
    obtain ⟨h₁,h₂,h₃,h₄⟩ := q.refine_second hm.symm hg
    exact Or.inr ⟨_,_,h₁,h₂,h₃,h₄⟩
  exact Or.inl ⟨_,_,q.positive hm⟩

end CrossZero.Cusp
