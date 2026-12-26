module

public import CrossZero.ProjectionEscape
public import CrossZero.WedgeTube

@[expose] public section

/-! A single orientation at every open turn, with reflection
performed on the actual physical comparison. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Projection
open Horizontal Saddle
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C M Q : ℝ} {p : Params}

lemma rev_n (p : Params) : (rev p).n = p.n := by
  simp [Params.n,bound,kInf,rev,Params.B,Params.k,Params.α]

lemma rev_oriented (p : Params) : orientation (rev p) = -orientation p := by
  simp only [orientation,special,Params.signedPhase,rev,Params.α,Params.b,Params.B,Params.k,
    neg_eq_zero,neg_neg,neg_mul]
  split <;> simp

lemma below_two (h : p.n < 2) : orientation p = 0 := by
  rw [orientation]
  split
  next hh =>
    obtain ⟨ha,hk,hB⟩ := hh
    simp [Params.n,bound,ha,hk,hB] at h
  next =>
    have he : regularBound p < 2 := (regularBound_n p).trans_lt h
    unfold regularBound at he
    split at he
    · assumption
    exact he.false.elim

def Rule (p : Params) (Q : ℝ) :=
  0 ≤ p.α → p.n < 3 → SmallDrift p → p.openTurn Q → p.D 1 Q = 0 → Oriented p Q

theorem rule : ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)), Rule z.1 z.2 := by
  suffices ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)),
      0 ≤ z.1.α ∧ z.1.n < 3 ∧ SmallDrift z.1 ∧ z.1.openTurn z.2 ∧ z.1.D 1 z.2 = 0 →
      Oriented z.1 z.2 from
    this.mono fun _ hi ha hn hd ho hz => hi ⟨ha,hn,hd,ho,hz⟩
  apply by_ultra_on
  intro V hV hv
  have hp := tendsto_fst.mono_left hV
  have hx := tendsto_snd.mono_left hV
  have ha := hv.mono fun _ hi => hi.1
  have hn := hv.mono fun _ hi => hi.2.1
  have hd := hv.mono fun _ hi => hi.2.2.1
  have ho := hv.mono fun _ hi => hi.2.2.2.1
  have hz := hv.mono fun _ hi => hi.2.2.2.2
  rcases Corner.select hp hx ha (ho.mono fun _ hi => hi.1) with hs|⟨C,hw⟩|he
  · filter_upwards [hs,ha,hd,ho,hz] with i hi ha' hd' ho' hz'
    exact of_directed (hi.2 ho'.passes ha' hd' hz')
  · exact window hp hx hw hn ha hd ho hz
  apply Eventually.mono (Corner.directed (u := Prod.snd) he hn ?_) (fun _ hi => of_directed hi)
  filter_upwards [hd,ho,hz] with i hi hh hj
  exact ⟨hi,⟨le_rfl,fun _ h => (le_antisymm h.2 h.1).symm ▸ hh⟩,hj⟩

lemma both (h : Rule p Q) (h' : Rule (rev p) Q)
    (hn : p.n < 3) (hd : SmallDrift p) (ho : p.openTurn Q) (hz : p.D 1 Q = 0) :
    Oriented p Q := by
  rcases le_total 0 p.α with ha|ha
  · exact h ha hn hd ho hz
  have hs : OpenSpan p Q Q := ⟨le_rfl,fun _ h => (le_antisymm h.2 h.1).symm ▸ ho⟩
  have hh := h' (neg_nonneg.mpr ha) (by rwa [rev_n]) hd.flip hs.flip.left
    (by rw [rev_D,Pi.neg_apply,hz,neg_zero])
  rwa [Oriented,rev_oriented,rev_D,deriv.neg,neg_mul_neg] at hh

def FullRule (p : Params) (Q : ℝ) := Corner.Rule p Q ∧ Rule p Q

lemma mass (hM : 256 ≤ M) :
    ∀ᶠ p in 𝓝 (0:Params), (∀ Q : ℝ, M < Q → FullRule p Q) →
      (∀ Q : ℝ, M < Q → FullRule (rev p) Q) → p.isolatedMass M ≤ p.n := by
  filter_upwards [Params.phase_positive,Params.high_counted_rolle,Corner.mass hM] with p hp hr hm h h'
  rcases lt_or_ge p.n 3 with hn|hn
  · apply Params.isolatedMass_le_iff.mpr
    intro s hs
    rcases s.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨l,hl,r,hr',_,_,ht,u,hu,hc⟩ := hr 1 one_ne_zero s he fun x hx =>
      ⟨hM.trans_lt (hs _ hx).1,(hs _ hx).2.1⟩
    obtain ⟨hv,hx,hi⟩ := hs _ hr'
    have hd : SmallDrift p :=
      ⟨hp r (by linarith) hx hi,(h _ hv).1.drift (h' _ hv).1 hx⟩
    have hcont : ContinuousOn (p.D 1) (Icc l r) :=
      fun Q hQ => ((ht Q hQ).D_smooth 1).here.continuousAt.continuousWithinAt
    have hh (Q) (hQ : Q ∈ Icc l r) (hz : p.D 1 Q = 0) : orientation p*deriv (p.D 1) Q < 0 := by
      have hg := (hs _ hl).1.trans_le hQ.1
      exact both (h _ hg).2 (h' _ hg).2 hn hd (ht _ hQ) hz
    rcases lt_or_ge p.n 2 with hn'|hn'
    · have he : u = ∅ := by
        by_contra hne
        obtain ⟨Q,hQ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hj := hh _ (hu Q hQ).1 (hu Q hQ).2
        rw [below_two hn',zero_mul] at hj
        exact hj.false
      have h₁ : 1 ≤ p.n := (show 1 ≤ regularBound p by unfold regularBound;split <;> decide).trans
        (regularBound_n p)
      simp only [he,Finset.sum_empty] at hc
      exact hc.trans (by simpa using h₁)
    exact hc.trans ((add_le_add_left (oriented_count hcont hh u hu) _).trans
      (by exact_mod_cast hn'))
  exact (hm (fun Q hQ => (h Q hQ).1) (fun Q hQ => (h' Q hQ).1)).trans (by exact_mod_cast hn)

theorem high : Params.HighBound := by
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp
    ((Corner.rule Corner.drift Corner.full_direction).and rule)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  have hM : 256 ≤ max 256 m := le_max_left ..
  refine ⟨max 256 m,by linarith,?_⟩
  filter_upwards [hS,rev_origin.eventually (eventually_mem_set.mpr hS),mass hM] with p hp hr hc
  exact Params.isolatedMass_le_iff.mp (hc
    (fun Q hQ => hs (a := (p,Q)) ⟨hp,hm _ ((le_max_right ..).trans hQ.le)⟩)
    (fun Q hQ => hs (a := (rev p,Q)) ⟨hr,hm _ ((le_max_right ..).trans hQ.le)⟩))

end CrossZero.UpperArc.Projection

namespace CrossZero

theorem projection_upper : ProjectionUpper :=
  Params.projectionUpper_iff.mpr UpperArc.Projection.high

end CrossZero
