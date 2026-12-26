module

public import CrossZero.PeakDominant
public import CrossZero.PeakWindow

@[expose] public section

/-! Return from the auxiliary reflection. No assumption on the sign
of the physical tilt is needed in this branch. -/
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


lemma by_ultra_forall {E : Type*} [Nonempty E] {A B : ι → E → Prop}
    (h : ∀ U : Ultrafilter ι, ↑U ≤ F → ∀ y : ι → E, (∀ᶠ i in (U : Filter ι), A i (y i)) →
      ∀ᶠ i in (U : Filter ι), B i (y i)) :
    ∀ᶠ i in F, ∀ t, A i t → B i t := by
  classical
  apply by_ultra
  intro U hU
  by_contra hn
  have he := Ultrafilter.eventually_not.mpr hn
  push Not at he
  let y (i : ι) := Classical.epsilon (fun t => A i t ∧ ¬B i t)
  have hh : ∀ᶠ i in (U : Filter ι), A i (y i) ∧ ¬B i (y i) :=
    he.mono fun _ hi => Classical.epsilon_spec hi
  obtain ⟨_,hi,hb⟩ := (hh.and (h U hU y (hh.mono fun _ hi => hi.1))).exists
  exact hi.2 hb

lemma regular_rev {q : Params} {Q : ℝ} (hr : q.regular Q) : (rev q).regular Q := by
  have he : (rev q).Gq Q = q.Gq Q := by
    simp [Params.Gq,G,rev,Params.B,Params.k,Params.α,Params.b,Params.δ]
  exact ⟨hr.1,he.trans_lt hr.2⟩

lemma SlowScale.restrict (k : SlowScale F P h L m γ) {F' : Filter ι} (hf : F' ≤ F) :
    SlowScale F' P h L m γ := by
  rcases k with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩
  · exact Or.inl ⟨h₁,h₂.filter_mono hf⟩
  exact Or.inr ⟨h₁,h₂,h₃.filter_mono hf⟩

namespace Limit
variable (s : Limit F P h u a)
include s

lemma reflect : Limit F (rev ∘ P) h u (-a) := by
  refine ⟨rev_origin.comp s.field,s.small,s.pos,?_,s.force,s.height⟩
  exact s.tilt.neg.congr (fun _ => (neg_div _ _).symm)

lemma lift_to {F' : Filter ι} (hf : F' ≤ F) {y : ι → ℝ}
    (hy : Tendsto (fun i => (h i)^2*y i) F' (𝓝 1)) :
    Limit F' P h y a :=
  ⟨s.field.mono_left hf,s.small.mono_left hf,s.pos.filter_mono hf,s.tilt.mono_left hf,
    s.force.mono_left hf,hy⟩

theorem dominant_signed_full
    (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ))
    (hk : SlowScale F P h L m γ)
    (hp : ∀ᶠ i in F, (P i).b/L i ≠ 0)
    (ha : Tendsto (fun i => (P i).α/h i/((P i).b/L i)) F (𝓝 0))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i) ∧ (P i).D 1 (u i) = 0) :
    ∀ᶠ i in F, 0 < (P i).b * deriv ((P i).D 1) (u i) ∧
      (0 < (P i).phaseDefect → Bstar (P i).k < (P i).B) := by
  apply by_ultra
  intro V hV
  have hv := s.lift_to hV (s.height.mono_left hV)
  rcases Ultrafilter.eventually_or.mp ((hp.filter_mono hV).mono fun _ hi => lt_or_gt_of_ne hi.symm)
    with hh|hh
  · have he := hv.dominant_full (hL.mono_left hV) (hl.filter_mono hV) (hm.mono_left hV)
      (hb.mono_left hV) (hg.mono_left hV) (hk.restrict hV) hh (ha.mono_left hV)
      (hd.filter_mono hV) (hu.filter_mono hV)
    filter_upwards [he,hh,hl.filter_mono hV] with i hi hp' hl'
    exact ⟨mul_pos ((div_pos_iff_of_pos_right hl').mp hp') hi.1,hi.2⟩
  have h₁ : Tendsto (fun i => (rev (P i)).b/L i) F (𝓝 (-β)) :=
    hb.neg.congr fun _ => (neg_div _ _).symm
  have h₂ : Tendsto (fun i => (rev (P i)).α/h i/((rev (P i)).b/L i)) F (𝓝 0) := by
    apply ha.congr
    intro i
    change _ = -(P i).α/h i/(-(P i).b/L i)
    simp only [div_eq_mul_inv,neg_mul,inv_neg,mul_neg,neg_neg]
  have h₃ : ∀ᶠ i in (V : Filter ι), 0 < (rev (P i)).b/L i := by
    filter_upwards [hh] with i hi
    change 0 < -(P i).b/L i
    rw [neg_div]
    exact neg_pos.mpr hi
  have h₄ := hv.reflect.dominant_full (hL.mono_left hV) (hl.filter_mono hV) (hm.mono_left hV)
    (h₁.mono_left hV) (hg.mono_left hV) (hk.restrict hV) h₃ (h₂.mono_left hV)
    (by
      filter_upwards [hd.filter_mono hV] with i hi
      change |-(P i).δ| ≤ (rev (P i)).phaseDefect
      rwa [abs_neg,rev_phase])
    (by
      filter_upwards [hu.filter_mono hV] with i hi
      refine ⟨regular_rev hi.1,rev_passes hi.2.1,?_⟩
      rw [Function.comp_apply,rev_D,Pi.neg_apply,hi.2.2,neg_zero])
  filter_upwards [h₄,h₃,hl.filter_mono hV] with i hi hp' hl'
  have hh' := mul_pos ((div_pos_iff_of_pos_right hl').mp hp') hi.1
  rw [Function.comp_apply,rev_D,deriv.neg,show (rev (P i)).b = -(P i).b from rfl,neg_mul_neg] at hh'
  exact ⟨hh',fun hφ => hi.2 (by rwa [Function.comp_apply,rev_phase])⟩

theorem dominant_signed
    (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ))
    (hk : SlowScale F P h L m γ)
    (hp : ∀ᶠ i in F, (P i).b/L i ≠ 0)
    (ha : Tendsto (fun i => (P i).α/h i/((P i).b/L i)) F (𝓝 0))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i) ∧ (P i).D 1 (u i) = 0) :
    ∀ᶠ i in F, 0 < (P i).b * deriv ((P i).D 1) (u i) := by
  exact (s.dominant_signed_full hL hl hm hb hg hk hp ha hd hu).mono fun _ hi => hi.1

end Limit
end CrossZero.UpperArc.Peak
