module

public import CrossZero.CornerSelect
public import CrossZero.NegativeUpper

@[expose] public section

/-! Reduction of the three-cycle bound to two statements at the
remaining endpoint. No reduction in the dimension of the original
space of fields is made in the conclusion. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q : ℝ} {p : Params} {U : Ultrafilter ι}
namespace Corner
variable {R : ℝ} {x : ι → ℝ}

def Drift : Prop :=
  ∀ {ι : Type} {U : Ultrafilter ι} {P : ι → Params} {u : ι → ℝ},
    Escape (U : Filter ι) P (fun i => (P i).α) u 1 0 →
    (∀ᶠ i in (U : Filter ι), (P i).root (u i)) →
    ∀ᶠ i in (U : Filter ι), 2*|(P i).δ| ≤ (P i).phaseDefect

def Direction : Prop :=
  ∀ {ι : Type} {U : Ultrafilter ι} {P : ι → Params} {x u : ι → ℝ},
    Escape (U : Filter ι) P (fun i => (P i).α) x 1 0 →
    (∀ᶠ i in (U : Filter ι), SmallDrift (P i) ∧ OpenSpan (P i) (x i) (u i) ∧
      (P i).D 1 (x i) = 0) →
    ∀ᶠ i in (U : Filter ι), CriticalLast ((P i).D 1) (P i).signedPhase (u i) (x i)

def Rule (p : Params) (Q : ℝ) := 0 ≤ p.α →
  (p.root Q → 2*|p.δ| ≤ p.phaseDefect) ∧
    ∀ R, SmallDrift p → OpenSpan p Q R → p.D 1 Q = 0 →
      CriticalLast (p.D 1) p.signedPhase R Q

theorem rule (h : Drift) (d : Direction) :
    ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)), Rule z.1 z.2 := by
  have hd : ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)),
      0 ≤ z.1.α ∧ z.1.root z.2 → 2*|z.1.δ| ≤ z.1.phaseDefect := by
    apply by_ultra_on
    intro U hU hv
    have hp := tendsto_fst.mono_left hU
    have hu := tendsto_snd.mono_left hU
    rcases select hp hu (hv.mono fun _ hi => hi.1) (hv.mono fun _ hi => hi.2.1) with
      hs|⟨C,hw⟩|he
    · exact (hs.and hv).mono fun _ hi => hi.1.1 hi.2.2
    · filter_upwards [(windows C 1).filter_mono hU,hw,hv,hu.eventually (eventually_gt_atTop 256)]
        with i hi hh hr ht
      exact (hi ⟨hh,hr.2.1⟩).small ht hr.2
    exact h he (hv.mono fun _ hi => hi.2)
  have hc : ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)), ∀ R,
      0 ≤ z.1.α ∧ SmallDrift z.1 ∧ OpenSpan z.1 z.2 R ∧ z.1.D 1 z.2 = 0 →
      CriticalLast (z.1.D 1) z.1.signedPhase R z.2 := by
    apply Peak.by_ultra_forall
    intro U hU u hv
    have hp := tendsto_fst.mono_left hU
    have hx := tendsto_snd.mono_left hU
    have ha := hv.mono fun _ hi => hi.1
    rcases select hp hx ha (hv.mono fun _ hi => hi.2.2.1.left.1) with hs|⟨C,hw⟩|he
    · exact (hs.and hv).mono fun _ hi =>
        Or.inl (hi.1.2 hi.2.2.2.1.left.passes hi.2.1 hi.2.2.1 hi.2.2.2.2)
    · exact Window.critical hp hx hw ha (hv.mono fun _ hi => hi.2.1)
        (hv.mono fun _ hi => hi.2.2.1) (hv.mono fun _ hi => hi.2.2.2)
    exact d he (hv.mono fun _ hi => hi.2)
  exact (hd.and hc).mono fun _ hi ha =>
    ⟨fun hz => hi.1 ⟨ha,hz⟩,fun R hh ho hz => hi.2 R ⟨ha,hh,ho,hz⟩⟩

lemma Rule.drift (h : Rule p Q) (h' : Rule (rev p) Q) (hz : p.root Q) :
    2*|p.δ| ≤ p.phaseDefect := by
  rcases le_total 0 p.α with ha|ha
  · exact (h ha).1 hz
  have hr : (rev p).root Q := by
    refine ⟨Peak.regular_rev hz.1,rev_passes hz.2.1,?_⟩
    have he := hz.2.2
    rw [Params.f,FR_eq] at he
    rw [Params.f,FR_eq,rev_rev]
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  simpa only [rev_phase,show (rev p).δ = -p.δ from rfl,abs_neg] using
    (h' (neg_nonneg.mpr ha)).1 hr

lemma count (h : ∀ x, M < x → Rule p x)
    (ha : 0 ≤ p.α) (hd : SmallDrift p) (ho : OpenSpan p Q R) (hQ : M < Q)
    (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Icc Q R ∧ p.D 1 t = 0) :
    ∑ t ∈ s, zeroOrder (p.D 1) t ≤ 2 := by
  have hc : ContinuousOn (p.D 1) (Icc Q R) :=
    fun t ht => ((ho.2 t ht).D_smooth 1).here.continuousAt.continuousWithinAt
  exact critical_last_count (β := p.signedPhase) hc
    (fun _ ht => (h _ (hQ.trans_le ht.1) ha).2 _ hd (ho.restrict ht)) s hs

lemma mass (hM : 256 ≤ M) :
    ∀ᶠ p in 𝓝 (0:Params), (∀ Q : ℝ, M < Q → Rule p Q) →
      (∀ Q : ℝ, M < Q → Rule (rev p) Q) → p.isolatedMass M ≤ 3 := by
  filter_upwards [Params.phase_positive,Params.high_counted_rolle] with p hp hr h h'
  apply Params.isolatedMass_le_iff.mpr
  intro s hs
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨l,hl,r,hr',hlr,_,ht,u,hu,hc⟩ := hr 1 one_ne_zero s he fun x hx =>
    ⟨hM.trans_lt (hs _ hx).1,(hs _ hx).2.1⟩
  obtain ⟨hv,hx,hi⟩ := hs _ hr'
  have hd : SmallDrift p := ⟨hp r (by linarith) hx hi,(h _ hv).drift (h' _ hv) hx⟩
  have ho : OpenSpan p l r := ⟨hlr,ht⟩
  have hh : ∑ t ∈ u, zeroOrder (p.D 1) t ≤ 2 := by
    rcases le_total 0 p.α with ha|ha
    · exact count h ha hd ho (hs _ hl).1 u hu
    have hh := count h' (neg_nonneg.mpr ha) hd.flip ho.flip (hs _ hl).1 u
      (fun t ht => ⟨(hu t ht).1,by rw [rev_D,Pi.neg_apply,(hu t ht).2,neg_zero]⟩)
    simpa only [order_rev] using hh
  exact hc.trans ((add_le_add_left hh _).trans (by norm_num))

theorem upper (h : Drift) (d : Direction) : UniformUpper := by
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp (rule h d)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  have hM : 256 ≤ max 256 m := le_max_left ..
  refine normalized_upper_iff.mpr ⟨captureRadius (max 256 m),captureRadius_pos (by linarith),?_⟩
  filter_upwards [hS,rev_origin.eventually (eventually_mem_set.mpr hS),mass hM,
    Params.tube_le_high (show 64 ≤ max 256 m by linarith)] with p hp hr hc ht
  exact ht.trans (hc (fun Q hQ => hs (a := (p,Q)) ⟨hp,hm _ ((le_max_right ..).trans hQ.le)⟩)
    (fun Q hQ => hs (a := (rev p,Q)) ⟨hr,hm _ ((le_max_right ..).trans hQ.le)⟩))

end Corner
end CrossZero.UpperArc
