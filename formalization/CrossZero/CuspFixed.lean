module

public import CrossZero.CuspNesting

@[expose] public section

/-! The physical coefficient limit belongs to the open positive
sector. This keeps both scales positive in each inner limit. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc Realization
variable {K : Set BasePoint} {N n : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}

lemma phase_near : ∀ᶠ p : Params in 𝓝 0, ContinuousAt Params.phaseDefect p := by
  have hq : Continuous q₀ := by
    unfold q₀
    fun_prop (disch := intro x; positivity)
  have hd : Continuous (fun p : Params => 2-q₀ p.k) :=
    continuous_const.sub (hq.comp continuous_snd.fst)
  filter_upwards [(hd.tendsto 0).eventually (eventually_ne_nhds
    (by norm_num [Params.k,q₀] : 2-q₀ (0:Params).k ≠ 0))] with p hp
  have hb : ContinuousAt Bstar p.k :=
    (continuousAt_const.sub hq.continuousAt).div (continuousAt_const.sub hq.continuousAt) hp
  have hk : ContinuousAt (fun q : Params => q.k) p := continuousAt_snd.fst
  have he := hb.comp (f := fun q : Params => q.k) hk
  unfold Params.phaseDefect Params.b Params.α Params.k Params.B
  exact (continuousAt_snd.snd.snd.fst.add (continuousAt_snd.snd.fst.mul
    (hq.continuousAt.comp hk))).abs.add
    (continuousAt_snd.snd.fst.abs.mul (continuousAt_fst.sub he).abs)

lemma field_cont (c : ℝ) : Continuous (UpperArc.field c) := by
  have he : UpperArc.field c = fun z => (zoom z).1.actual c :=
    funext fun z => (actual_zoom c z).symm
  rw [he]
  exact (actual_c (r := 1) c).continuous.comp (zoom_c (s := 1)).continuous.fst

structure Fixed (c : ℝ) (w : Record) (z : Zoom) : Prop where
  field : UpperArc.field c z = w.1
  pos : 0 < z.1
  mass : 0 < z.2.1.m
  row : Row w.1
  drift : SmallDrift w.1

lemma Fixed.scaled (s : Fixed c w z) : 0 < (zoom z).1.m := mul_pos s.pos s.mass

lemma Fixed.tilt (s : Fixed c w z) (hc : 0 < c) : 0 < z.2.1.a := by
  have hp := s.row.pos
  rw [← s.field,← actual_zoom] at hp
  exact pos_of_mul_pos_right hp (mul_pos hc s.scaled).le

structure Inner (I : Filter Record) (A : Record → Zoom) (w : Record) (z : Zoom) (M : ℝ) : Prop where
  at_base : I ≤ 𝓝 w
  index : Tendsto A I (𝓝 z)
  solutions : ∀ᶠ u in I, u ∈ records
  before : ∀ᶠ u in I, Before M u.1 (level u)

lemma Inner.physical (s : Inner I A w z M) : Tendsto Prod.fst I (𝓝 w.1) :=
  (continuous_fst.tendsto w).mono_left s.at_base

lemma Inner.recip (s : Inner I A w z M) : Tendsto Prod.snd I (𝓝 w.2) :=
  (continuous_snd.tendsto w).mono_left s.at_base

lemma Nest.limits (s : Nest U V)
    (hz : Tendsto A (U.bind V : Filter Record) (𝓝 z))
    (he : ∀ᶠ i in (U.bind V : Filter Record), 0 < (A i).1 ∧ 0 < (A i).2.1.m ∧
      UpperArc.field c (A i) = i.1) :
    ∃ B : Record → Zoom, Tendsto B (U : Filter Record) (𝓝 z) ∧
      ∃ M, ∀ᶠ i in (U : Filter Record), Inner (V i) A i (B i) M ∧ Fixed c i (B i) := by
  obtain ⟨B,hB,hB'⟩ := nested_limit hz
  obtain ⟨M,hM⟩ := s.batch.before
  have ht : Tendsto Prod.fst (U : Filter Record) (𝓝 (0:Params)) :=
    (continuous_fst.tendsto (0:Record)).mono_left s.tend
  refine ⟨B,hB,M,?_⟩
  filter_upwards [s.row,s.fiber,hB',nested.mp s.support,nested.mp hM,nested.mp he,
    nested.mp s.batch.drift,ht.eventually phase_near] with i hr hi hb hs hm hv hd hp
  have hh : Inner (V i) A i (B i) M := ⟨hi,hb,hs,hm⟩
  have hf := tendsto_nhds_unique_of_eventuallyEq (((field_cont c).tendsto _).comp hb)
    hh.physical (hv.mono fun _ hu => hu.2.2)
  have h₁ : 0 ≤ (B i).1 := le_of_tendsto_of_tendsto tendsto_const_nhds hb.fst_nhds
    (hv.mono fun _ hu => hu.1.le)
  have h₂ : 0 ≤ (B i).2.1.m := le_of_tendsto_of_tendsto tendsto_const_nhds
    hb.snd_nhds.fst_nhds.fst_nhds.fst_nhds (hv.mono fun _ hu => hu.2.1.le)
  have hα : 0 < c*(B i).1*(B i).2.1.m*(B i).2.1.a := by
    change 0 < (UpperArc.field c (B i)).α
    rw [hf];exact hr.pos
  have h₁' : 0 < (B i).1 := h₁.lt_of_ne fun hh => by rw [← hh] at hα;simp at hα
  have h₂' : 0 < (B i).2.1.m := h₂.lt_of_ne fun hh => by rw [← hh] at hα;simp at hα
  refine ⟨hh,hf,h₁',h₂',hr,hr.phase,?_⟩
  exact le_of_tendsto_of_tendsto
    (hh.physical.snd_nhds.snd_nhds.snd_nhds.snd_nhds.abs.const_mul 2)
    (hp.tendsto.comp hh.physical) (hd.mono fun _ hu => hu.2)

end CrossZero.Cusp
