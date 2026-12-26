module

public import CrossZero.RadiusPolynomial
public import CrossZero.TripleFibres

@[expose] public section

/-! Approximation of the projection boundary by the first row, keeping
B fixed exactly.  The neighbourhood of the other coefficients is
arbitrary, once the pair (B,k) has been chosen. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

open Power.Upper

lemma boundary_sharp {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.1 < 0 → x.2 = crit x.1 →
      ∀ P : Params → Prop, (∀ᶠ p in 𝓝 (Power.Upper.base x), P p) →
      ∃ p : Params, p.B = x.1 ∧ P p ∧ Realizes p.field H 3 ε := by
  obtain ⟨M,_,hv⟩ := Params.realizes_of_simple he
  filter_upwards [eventually_eventually_nhds.mpr (three_shots (le_max_left 1024 M)),
    eventually_eventually_nhds.mpr critical_side,
    base_limit.eventually (eventually_eventually_nhds.mpr hv)] with x hx hh h₀ hb hk P hp
  have hn : x.2 < 0 := by
    rw [hk,crit]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hb (by linarith))
      (sq_pos_of_pos (by linarith))
  have ht : Tendsto (fun k => (x.1,k)) (𝓝[<] x.2) (𝓝 x) :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hbase : Continuous (Power.Upper.base) := by unfold Power.Upper.base; fun_prop
  obtain ⟨k,hk',hs,hg,ht'⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (a := x.2) (s := Iio x.2))).and ((ht.eventually hx).and
    ((ht.eventually hh).and ((hbase.continuousAt.tendsto.comp ht).eventually
      (eventually_eventually_nhds.mpr (hp.and h₀)))))).exists
  change k < x.2 at hk'
  have hs' := hg.mp (show k < crit x.1 by rwa [← hk])
  obtain ⟨D,_,h⟩ := hs (hk'.trans hn) hs'
  obtain ⟨a,b,⟨hP,hr⟩,Q,hi,hq⟩ := (h _ ht').exists
  exact ⟨(x.1,k,a,b,a*D),rfl,hP,hr _
    ⟨Q,hi,fun i => ⟨(le_max_right _ _).trans_lt (hq i).1,(hq i).2⟩⟩⟩

end CrossZero.Radius
