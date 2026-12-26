module

public import CrossZero.PathUniform

@[expose] public section

/-! Two multiplicity budgets, first on the whole high section,
then on the part before a fixed saddle cut. These bounds apply to
arbitrary closing turns, without assuming isolation. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}

structure Counts (p : Params) (M ε : ℝ) : Prop where
  all : ∀ s : Finset ℝ, (∀ Q ∈ s, M < Q ∧ p.root Q) → ∑ x ∈ s, zeroOrder p.f x ≤ 3
  band : ∀ s : Finset ℝ, (∀ Q ∈ s, M < Q ∧ p.root Q ∧ Band 1 ε p Q) →
    ∑ x ∈ s, zeroOrder p.f x ≤ 2

theorem budgets (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), 0 ≤ p.α → 0 < p.phaseDefect →
      Counts p M ε := by
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp (Corner.rule Corner.drift Corner.full_direction)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  obtain ⟨n,hn,he⟩ := uniform_estimates 1 hε 1
  let M := max m n
  have hM := hn.trans (le_max_right m n)
  refine ⟨M,hM,?_⟩
  filter_upwards [hS,he,Params.high_counted_rolle] with p hp hb hr ha hd
  have hw (x : ℝ) (hx : M < x) : Corner.Rule p x :=
    hs (a := (p,x)) ⟨hp,hm _ ((le_max_left ..).trans hx.le)⟩
  constructor
  · intro s h
    rcases s.eq_empty_or_nonempty with h₀|h₀
    · simp [h₀]
    obtain ⟨l,hl,r,hr',hlr,_,ht,u,hu,hc⟩ := hr 1 one_ne_zero s h₀ fun x hx =>
      ⟨hM.trans_lt (h _ hx).1,(h _ hx).2⟩
    have hδ : SmallDrift p := ⟨hd,(hw _ (h _ hr').1 ha).1 (h _ hr').2⟩
    have hi := Corner.count hw ha hδ ⟨hlr,ht⟩ (h _ hl).1 u hu
    exact hc.trans ((add_le_add_left hi _).trans (by norm_num))
  intro s h
  rcases s.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  obtain ⟨l,hl,r,hr',hlr,_,ht,u,hu,hc⟩ := hr 1 one_ne_zero s h₀ fun x hx =>
    ⟨hM.trans_lt (h _ hx).1,(h _ hx).2.1⟩
  have hδ := (hw _ (h _ hr').1 ha).1 (h _ hr').2.1
  have hcont : ContinuousOn (p.D 1) (Icc l r) :=
    fun x hx => ((ht _ hx).D_smooth 1).here.continuousAt.continuousWithinAt
  have hi : ∑ x ∈ u, zeroOrder (p.D 1) x ≤ 1 := by
    refine oriented_count hcont (β := p.signedPhase) ?_ u hu
    intro x hx hz
    have hx' := (h _ hl).1.trans_le hx.1
    have hv := (h _ hr').2.2.inward hε' (by linarith) hx.2
    exact (hb x ((le_max_right ..).trans_lt hx') hv).2 (ht _ hx).passes hz ha hd hδ
  exact hc.trans ((add_le_add_left hi _).trans (by norm_num))

lemma counts_near (hc : 0 < c) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ M : ℝ, 256 ≤ M ∧ Uniform (fun r g δ => Counts (params (c*r) g δ) M ε) := by
  obtain ⟨M,hM,he⟩ := budgets hε hε'
  have ht : ContinuousAt q₀ 0 := by unfold q₀;fun_prop (disch := norm_num)
  have hh : Tendsto (fun r : ℝ => -(c*r)^2) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousAt (fun r : ℝ => -(c*r)^2) 0 := by fun_prop
    simpa using (hh.continuousWithinAt (s := Ioi (0:ℝ))).tendsto
  refine ⟨M,hM,?_⟩
  unfold Uniform
  filter_upwards [params_near c he,hh.eventually (ht.eventually (gt_mem_nhds
    (by norm_num [q₀,μ] : q₀ 0 < μ))),self_mem_nhdsWithin]
    with r hr h h₀ g δ hg hd
  have hp := mul_pos hc (show 0 < r from h₀)
  apply hr g δ hg hd hp.le
  have hn : -μ*(c*r)+(c*r)*q₀ (-(c*r)^2) < 0 := by
    linarith [mul_lt_mul_of_pos_left h hp]
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr hn.ne) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end CrossZero.Transition
