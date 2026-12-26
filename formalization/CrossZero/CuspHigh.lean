module

public import CrossZero.CuspReflect

@[expose] public section

/-! Orientation of the logarithmic test on the entire open interval
preceding a triple root. In particular there is no loss of order. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

open UpperArc Saddle Realization Mixed
variable {p p' : Params} {Q M a : ℝ}

@[fun_prop] lemma base_continuous : Continuous base := by
  unfold base Params.B Params.k Params.α
  fun_prop

lemma row_near : ∀ᶠ p : Params in 𝓝 0, 0 < p.α → p.n = 3 → Row p := by
  have ht : Tendsto base (𝓝 0) (𝓝 0) := base_continuous.tendsto _
  filter_upwards [ht.eventually thin_gap] with p hp ha hn
  refine ⟨ha,?_,hn⟩
  rw [Params.n,bound] at hn
  split at hn
  next h => exact h.2.2
  split at hn
  next h => exact hp h.2.1 h.2.2.2
  split_ifs at hn <;> contradiction

lemma row_same (h : Row p) (he : base p' = base p) : Row p' := by
  have h₁ : p'.B = p.B := congrArg (fun x : Space => x.1) he
  have h₂ : p'.k = p.k := congrArg (fun x : Space => x.2.1) he
  have h₃ : p'.α = p.α := congrArg (fun x : Space => x.2.2) he
  exact ⟨h₃.trans_gt h.pos,by rw [h₁,h₂];exact h.gap,by
    rw [Params.n,h₁,h₂,h₃];exact h.num⟩

def Before (M : ℝ) (p : Params) (Q : ℝ) : Prop :=
  ∀ t, M < t → t < Q → OpenSpan p t Q → 0 < p.D 1 t

lemma before (h : Triple p Q) (hn : 0 < deriv (deriv (p.D 1)) Q)
    (r : Row p) (hd : SmallDrift p) (hw : ∀ t, M < t → Corner.Rule p t) :
    Before M p Q := by
  intro t ht htq ho
  have hc : ContinuousOn (p.D 1) (Icc t Q) :=
    fun u hu => ((ho.2 u hu).D_smooth 1).here.continuousAt.continuousWithinAt
  have hs (u : ℝ) (hu : u ∈ Ico t Q) (hz : p.D 1 u = 0) : deriv (p.D 1) u < 0 :=
    neg_of_mul_neg_right (((hw _ (ht.trans_le hu.1) r.pos.le).2 _ hd
      (ho.restrict (Ico_subset_Icc_self hu)) hz).before ⟨hu.2,le_rfl⟩ h.2.2.1) r.signed.le
  have he (u) (hu : u ∈ Ico t Q) : p.D 1 u ≠ 0 := fun hz =>
    no_earlier hu.2 (hc.mono (Icc_subset_Icc hu.1 le_rfl)) hz h.2.2.1 h.2.2.2 hn
      fun v hv => hs v ⟨hu.1.trans hv.1,hv.2⟩
  by_contra! hneg
  obtain ⟨v,hv,hv'⟩ := critical_minimum_left htq hc h.2.2.1 h.2.2.2 hn
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc hv.1.le
    (hc.mono (Icc_subset_Icc le_rfl hv.2.le)) (show (0:ℝ) ∈ Icc (p.D 1 t) (p.D 1 v)
      from ⟨hneg,hv'.le⟩)
  exact he u ⟨hu.1,hu.2.trans_lt hv.2⟩ hz

structure Oriented (M : ℝ) (p : Params) (Q : ℝ) : Prop where
  high : 1/2 < Q
  drift : SmallDrift p
  pos : 0 < deriv (deriv (p.D 1)) Q
  early : Before M p Q
  split : Rank (base p) (vars p Q) → Splits p Q

theorem orientation :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p : Params in 𝓝 0, ∀ Q, M < Q → Row p →
      Triple p Q → Oriented M p Q := by
  obtain ⟨A,hA,hc⟩ := Transition.budgets (ε := 1) one_pos le_rfl
  obtain ⟨S,hS,T,hT,hst⟩ := mem_prod_iff.mp (Corner.rule Corner.drift Corner.full_direction)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hT
  refine ⟨max A m,hA.trans (le_max_left ..),?_⟩
  filter_upwards [hS,eventually_eventually_nhds.mpr hc] with p hp hc' Q hq r h
  have hh : ∀ t, max A m < t → Corner.Rule p t :=
    fun t ht => hst (a := (p,t)) ⟨hp,hm _ ((le_max_right ..).trans ht.le)⟩
  have h₀ := hh Q hq r.pos.le
  have hd : SmallDrift p := ⟨r.phase,h₀.1 h.root⟩
  have ho : OpenSpan p Q Q := ⟨le_rfl,fun _ ht => (le_antisymm ht.2 ht.1).symm ▸ h.1⟩
  have hn := ((h₀.2 _ hd ho h.2.2.1).multiple h.2.2.2).2
  have hA' : 1/2 ≤ A := by linarith
  have hq' := (le_max_left ..).trans_lt hq
  refine ⟨hA'.trans_lt hq',hd,hn,before h hn r hd hh,fun hr => ?_⟩
  apply split hr h hn hA' hq'
  filter_upwards [hc'] with p' hp' he
  have h' := row_same r he
  exact hp' h'.pos.le h'.phase

lemma oriented_high : ∃ M : ℝ, 256 ≤ M ∧
    ∀ᶠ v in (𝓝 (0:Params) ×ˢ (atTop : Filter ℝ)), Row v.1 → Triple v.1 v.2 →
      Oriented M v.1 v.2 := by
  obtain ⟨M,hM,he⟩ := orientation
  exact ⟨M,hM,((tendsto_fst.eventually he).and
    (tendsto_snd.eventually (eventually_gt_atTop M))).mono fun _ hi => hi.1 _ hi.2⟩

lemma n_alpha (hn : p.n = 3) : p.α ≠ 0 := by
  rw [Params.n,bound] at hn
  split_ifs at hn <;> first | contradiction | tauto

lemma reflect_limit : Tendsto (fun v : Params × ℝ => (rev v.1,v.2))
    (𝓝 (0:Params) ×ˢ (atTop : Filter ℝ)) (𝓝 (0:Params) ×ˢ (atTop : Filter ℝ)) :=
  (rev_origin.comp tendsto_fst).prodMk tendsto_snd

theorem high_multiplicity :
    ∀ᶠ v in (𝓝 (0:Params) ×ˢ (atTop : Filter ℝ)), v.1.n = 3 → Triple v.1 v.2 →
      IsLimitCycle v.1.field (v.1.rootOrbit v.2) ∧
      limitCycleMultiplicity v.1.field (v.1.rootOrbit v.2) = 3 ∧
      Qmax (v.1.rootOrbit v.2) = v.2 := by
  obtain ⟨_,_,he⟩ := oriented_high
  have hs := (tendsto_fst.eventually row_near).and he
  filter_upwards [hs,reflect_limit.eventually hs] with v hp hr hn h
  rcases (n_alpha hn).lt_or_gt with ha|ha
  · have hi := hr.2 (hr.1 (neg_pos.mpr ha) (by rw [Projection.rev_n]; exact hn)) h.flip
    have hh : 0 < deriv (deriv ((rev v.1).D 1)) v.2 := hi.pos
    have he' : deriv (-v.1.D 1) = -deriv (v.1.D 1) := by ext; rw [deriv.neg];rfl
    rw [rev_D,he',deriv.neg,neg_pos] at hh
    exact multiplicity h hi.high hh.ne
  have hi := hp.2 (hp.1 ha hn) h
  exact multiplicity h hi.high hi.pos.ne'

end CrossZero.Cusp
