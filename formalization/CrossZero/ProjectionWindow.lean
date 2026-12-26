module

public import CrossZero.WindowCritical
public import CrossZero.PeakEndPhysical

@[expose] public section

/-! Orientation of every zero below the three-cycle sectors. With zero
tilt on the negative side the remaining odd coefficient gives the sign. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Projection
open Horizontal Saddle
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C M Q : ℝ} {p : Params}

def special (p : Params) : Prop := p.α = 0 ∧ p.k < 0 ∧ Bstar p.k < p.B
instance (p : Params) : Decidable (special p) := by unfold special;infer_instance
def orientation (p : Params) := if special p then -p.b else p.signedPhase

def Oriented (p : Params) (Q : ℝ) := orientation p * deriv (p.D 1) Q < 0

lemma of_directed (hd : p.directed Q) : Oriented p Q := by
  have ha : p.α ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd.ne)
  rwa [Oriented,orientation,ite_eq_right (fun h => ha h.1)]

lemma flat (hn : p.n < 3) (hk : p.k < 0) (hb : Bstar p.k < p.B) : p.α = 0 := by
  by_contra ha
  rw [Params.n,bound,ite_eq_left ⟨ha,hk,hb⟩] at hn
  exact hn.false

lemma dominant (s : Peak.Limit F P h u a)
    (hn : ∀ᶠ i in F, (P i).n < 3)
    (hd : ∀ᶠ i in F, SmallDrift (P i))
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i) ∧ (P i).D 1 (u i) = 0)
    (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ))
    (hk : Peak.SlowScale F P h L m γ)
    (hp : ∀ᶠ i in F, (P i).b/L i ≠ 0)
    (ha : Tendsto (fun i => (P i).α/h i/((P i).b/L i)) F (𝓝 0)) :
    ∀ᶠ i in F, Oriented (P i) (u i) := by
  have hh := s.dominant_signed_full hL hl hm hb hg hk hp ha (hd.mono fun _ hi => hi.simple.2) hu
  filter_upwards [hh,hn,s.force_negative,hd] with i hi hn' hk' hd'
  have hg' := hi.2 hd'.1
  have hj : special (P i) := ⟨flat hn' hk' hg',hk',hg'⟩
  rw [Oriented,orientation,ite_eq_left hj,neg_mul]
  exact neg_neg_of_pos hi.1

theorem peak (s : Peak.Limit (U : Filter ι) P h u a)
    (hn : ∀ᶠ i in (U : Filter ι), (P i).n < 3)
    (ha : ∀ᶠ i in (U : Filter ι), 0 ≤ (P i).α)
    (hd : ∀ᶠ i in (U : Filter ι), SmallDrift (P i))
    (ho : ∀ᶠ i in (U : Filter ι), (P i).openTurn (u i))
    (hz : ∀ᶠ i in (U : Filter ι), (P i).D 1 (u i) = 0) :
    ∀ᶠ i in (U : Filter ι), Oriented (P i) (u i) := by
  have hB : Tendsto (fun i => (P i).B) (U : Filter ι) (𝓝 0) := s.field.fst_nhds
  have hb : Tendsto (fun i => (P i).b) (U : Filter ι) (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have ht := ho.mono fun _ hi => And.intro hi.1 hi.passes
  have hu := (ht.and hz).mono fun _ hi => And.intro hi.1.1 (And.intro hi.1.2 hi.2)
  have hf := hd.mono fun _ hi => hi.1
  obtain ⟨L,m,β,γ,q⟩ := Scale.select (U := U) s.small hb hB s.pos
  rcases q.nonneg.eq_or_lt with hm|hm
  · have hp := s.dominant_pos q hm.symm ht
    obtain ⟨h₁,h₂,h₃,h₄⟩ := q.refine_second hm.symm hp
    have h₅ := h₂.mono fun _ hi => hi.1
    rcases Peak.physical_ratio s.pos h₅ ha hf with ⟨hα,_,_⟩|⟨hα,hβ⟩
    · filter_upwards [hα,s.force_negative,s.star_negative,h₅,hn] with i hi hk h₀ h₆ hn'
      exact (hi.ne' (flat hn' hk (h₀.trans (Real.sqrt_pos.mp h₆)))).elim
    have h₆ : ∀ᶠ i in (U : Filter ι), (P i).B/(Real.sqrt (P i).B)^2 = 1 := by
      filter_upwards [h₂] with i hi
      exact (div_eq_iff (sq_pos_of_pos hi.1).ne').mpr (by rw [one_mul];exact hi.2)
    have h₇ : Tendsto (fun i => (P i).B/(Real.sqrt (P i).B)^2) (U : Filter ι) (𝓝 1) :=
      tendsto_const_nhds.congr' (h₆.mono fun _ hi => hi.symm)
    exact dominant s hn hd hu h₁ h₅ h₃ h₄ h₇ (Or.inr ⟨rfl,rfl,h₆⟩) hα hβ
  obtain ⟨h₁,h₂⟩ := q.positive hm
  rcases Peak.physical_ratio s.pos s.pos ha hf with ⟨hα,_,hβ⟩|⟨hα,hβ⟩
  · have hh := s.bounded_comparable_full h₁ h₂ hα hβ (hd.mono fun _ hi => hi.simple) ht s.height
    filter_upwards [hh,hα,s.force_negative,hn,hz] with i hi ha' hk hn' hz'
    have h₃ : (P i).B ≤ Bstar (P i).k := not_lt.mp fun h => ha'.ne' (flat hn' hk h)
    exact of_directed ((hi le_rfl hz').2 (mul_nonpos_of_nonneg_of_nonpos ha'.le (sub_nonpos.mpr h₃)))
  have h₃ := s.pos.mono fun _ hi => div_self hi.ne'
  have h₄ : Tendsto (fun i => h i/h i) (U : Filter ι) (𝓝 1) :=
    tendsto_const_nhds.congr' (h₃.mono fun _ hi => hi.symm)
  exact dominant s hn hd hu s.small s.pos h₄ h₁ h₂ (Or.inl ⟨rfl,h₃⟩) hα hβ

theorem window
    (hp : Tendsto P (U : Filter ι) (𝓝 0)) (hu : Tendsto u (U : Filter ι) atTop)
    (hw : ∀ᶠ i in (U : Filter ι), Window C (P i) (u i))
    (hn : ∀ᶠ i in (U : Filter ι), (P i).n < 3)
    (ha : ∀ᶠ i in (U : Filter ι), 0 ≤ (P i).α)
    (hd : ∀ᶠ i in (U : Filter ι), SmallDrift (P i))
    (ho : ∀ᶠ i in (U : Filter ι), (P i).openTurn (u i))
    (hz : ∀ᶠ i in (U : Filter ι), (P i).D 1 (u i) = 0) :
    ∀ᶠ i in (U : Filter ι), Oriented (P i) (u i) := by
  rcases Window.select hp hu (hw.and (ho.mono fun _ hi => hi.1)) with ⟨_,_,s⟩|⟨_,s⟩
  · exact (s.directed ((ho.mono fun _ hi => hi.passes).and hz) ha hd).mono
      fun _ hi => of_directed hi
  exact peak s hn ha hd ho hz

end CrossZero.UpperArc.Projection
