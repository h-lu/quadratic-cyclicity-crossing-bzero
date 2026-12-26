module

public import CrossZero.DistanceTurns

@[expose] public section

/-! A multiplicity budget on every bounded interior band. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open UpperArc Radius

lemma interior_budget (C : ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), Realization.Row p →
      ∀ s : Finset ℝ, (∀ Q ∈ s, M < Q ∧ p.root Q ∧ Band C ε p Q) →
        ∑ x ∈ s, zeroOrder p.f x ≤ 2 := by
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp (Corner.rule Corner.drift Corner.full_direction)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  obtain ⟨n,hn,he⟩ := uniform_estimates C hε 1
  let M := max m n
  have hM := hn.trans (le_max_right m n)
  refine ⟨M,hM,?_⟩
  filter_upwards [hS,he,Params.high_counted_rolle] with p hp hb hr hrow
  have ha := hrow.pos.le
  have hd := hrow.phase
  have hw (x : ℝ) (hx : M < x) : Corner.Rule p x :=
    hs (a := (p,x)) ⟨hp,hm _ ((le_max_left ..).trans hx.le)⟩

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

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}
namespace Family
variable (s : Family F D Y Γ)
include s

lemma leaves (C : ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ i in F, ¬ Band C ε (principal (Y i)) (largest (Y i) (Γ i)) := by
  classical
  obtain ⟨M,hM,h⟩ := interior_budget C hε hε'
  filter_upwards [s.distinct,s.high M,s.roots,s.row,
    (principal_limit.comp s.field).eventually h] with i hi ht hr hw hb he
  let q := heights (Y i) (Γ i)
  have hh : ∀ x ∈ Finset.univ.image q, M < x ∧ (principal (Y i)).root x ∧
      Band C ε (principal (Y i)) x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨ht j,hr j,he.inward hε' (by dsimp [q]; linarith [ht j]) (le_largest _ _ _)⟩
  have hu := hb hw _ hh
  rw [Finset.sum_image hi.injOn] at hu
  have hl : (3:ℕ∞) ≤ ∑ j : Fin 3, zeroOrder (principal (Y i)).f (q j) := by
    rw [show (3:ℕ∞) = ∑ _ : Fin 3, (1:ℕ∞) by simp]
    exact Finset.sum_le_sum fun j _ => one_le_zeroOrder.mpr (hr j).2.2
  exact (by norm_num : ¬(3:ℕ∞) ≤ 2) (hl.trans hu)

end Family
end CrossZero.Distance
