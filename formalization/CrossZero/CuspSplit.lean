module

public import CrossZero.CuspSigns

@[expose] public section

/-! The two varying coefficients alone produce three distinct, simple,
arbitrarily close closed turns. The multiplicity budget is applied to the
three roots in the same perturbed field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

open Mixed Transition Realization
variable {p : Params} {Q a b M : ℝ}

def Splits (p : Params) (Q : ℝ) : Prop :=
  ∀ U ∈ 𝓝 (p,Q), ∃ p' : Params, base p' = base p ∧ ∃ u : Fin 3 → ℝ,
    StrictMono u ∧ ∀ i, (p',u i) ∈ U ∧ p'.simpleRoot (u i)

lemma split_three (hc : Counts p M 1) (hm : 1/2 ≤ M) (hM : M < a)
    (ha : a < Q) (hb : Q < b) (ho : ∀ t ∈ Icc a b, p.openTurn t)
    (hl : 0 < p.f a) (hr : p.f b < 0) (he : p.f Q = 0) (hd : p.D 1 Q < 0) :
    ∃ u : Fin 3 → ℝ, StrictMono u ∧ ∀ i, u i ∈ Icc a b ∧ p.simpleRoot (u i) := by
  obtain ⟨⟨x,hx,hx'⟩,z,hz,hz'⟩ := two_more ha hb ho hl hr he hd
  let S := Icc a b
  have ht (y : ℝ) (hy : y ∈ S) : 1/2 < y := hm.trans_lt (hM.trans_le hy.1)
  have hu : Bound p.f S 3 := by
    intro s hs
    exact hc.all s fun t h => ⟨hM.trans_le (hs t h).1.1,(ho t (hs t h).1).1,
      (ho t (hs t h).1).passes,(hs t h).2⟩
  have h₁ : x ∈ S := ⟨hx.1.le,(hx.2.trans hb).le⟩
  have h₂ : Q ∈ S := ⟨ha.le,hb.le⟩
  have h₃ : z ∈ S := ⟨(ha.trans hz.1).le,hz.2.le⟩
  have h₄ := hx.2.trans hz.1
  have hs : StrictMono ![x,Q,z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
      first | exact hx.2 | exact hz.1 | exact h₄
  refine ⟨_,hs,?_⟩
  intro i
  fin_cases i
  · exact ⟨h₁,ht _ h₁,ho _ h₁,hx',simple_third hu h₂ h₃ h₁ he hz' hx'
      hz.1.ne hx.2.ne' h₄.ne' (ho _ h₁)⟩
  · exact ⟨h₂,ht _ h₂,ho _ h₂,he,hd.ne⟩
  exact ⟨h₃,ht _ h₃,ho _ h₃,hz',simple_third hu h₁ h₂ h₃ hx' he hz'
    hx.2.ne h₄.ne hz.1.ne (ho _ h₃)⟩

lemma push_middle (r : Rank (base p) (vars p Q)) (h : Triple p Q)
    (hn : 0 < deriv (deriv (p.D 1)) Q) (V : Set (Params × ℝ)) (hv : V ∈ 𝓝 (p,Q)) :
    ∃ v ∈ V, base v.1 = base p ∧ v.1.f v.2 = 0 ∧ v.1.D 1 v.2 < 0 := by
  have hr : Nondegenerate (base p) (vars p Q) := ⟨r,hn.ne'⟩
  obtain ⟨g,ha,he,hi,_⟩ := hr.inverse h
  let z : ℝ → Space × Space := fun t => (base p,0,-t,0)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (base p,0)) := by
    have hc : ContinuousAt z 0 := by unfold z;fun_prop
    exact (show z 0 = (base p,0) by simp [z]) ▸ (hc.continuousWithinAt (s := Ioi 0)).tendsto
  have ht : Tendsto (fun t => unpack (base p,g (z t))) (𝓝[>] 0) (𝓝 (p,Q)) := by
    have ht' := ha.continuousAt.tendsto.comp hz
    rw [he] at ht'
    exact (unpack_continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht')
  obtain ⟨t,hm,hv',ht'⟩ := ((ht.eventually hv).and ((hz.eventually hi).and self_mem_nhdsWithin)).exists
  have h' := hv'.2
  refine ⟨_,hm,rfl,congrArg Prod.fst h',?_⟩
  exact (congrArg (fun v : Space => v.2.1) h').trans_lt (neg_lt_zero.mpr ht')

set_option maxHeartbeats 500000 in
theorem split (r : Rank (base p) (vars p Q)) (h : Triple p Q)
    (hn : 0 < deriv (deriv (p.D 1)) Q) (hm : 1/2 ≤ M) (hq : M < Q)
    (hc : ∀ᶠ p' : Params in 𝓝 p, base p' = base p → Counts p' M 1) : Splits p Q := by
  intro U hU
  have hv : ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), v ∈ U ∧ v.1.openTurn v.2 ∧ M < v.2 :=
    (eventually_mem_set.mpr hU).and (h.1.eventually_joint.and
      (continuousAt_snd.eventually (lt_mem_nhds hq)))
  rw [nhds_prod_eq] at hv
  obtain ⟨S,hS,T,hT,hst⟩ := mem_prod_iff.mp hv
  obtain ⟨u,v,huv,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨hl,hr⟩ := h.signs hn
  obtain ⟨a,ha,ha'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT huv.1)).and hl).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT huv.2)).and hr).exists
  have hsub (t) (ht : t ∈ Icc a b) : t ∈ T :=
    hs ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩
  have h₂ (t) (ht : t ∈ Icc a b) : ContinuousAt (fun v : Params × ℝ => v.1.f t) (p,Q) := by
    have hj : p.openTurn t := (hst (a := (p,t)) ⟨mem_of_mem_nhds hS,hsub t ht⟩).2.1
    exact hj.f_joint_smooth.continuousAt.comp (x := (p,Q)) (f := fun v : Params × ℝ => (v.1,t)) (by fun_prop)
  have hab := ha.2.trans hb.1
  have hne : ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), v.1 ∈ S ∧ v.2 ∈ Ioo a b ∧
      0 < v.1.f a ∧ v.1.f b < 0 ∧ (base v.1 = base p → Counts v.1 M 1) :=
    ((continuous_fst.tendsto (p,Q)).eventually (eventually_mem_set.mpr hS)).and (((continuous_snd.tendsto (p,Q)).eventually
      (eventually_mem_set.mpr (Ioo_mem_nhds ha.2 hb.1))).and (((h₂ a (left_mem_Icc.mpr hab.le)).eventually
        (lt_mem_nhds ha')).and (((h₂ b (right_mem_Icc.mpr hab.le)).eventually
          (gt_mem_nhds hb')).and ((continuous_fst.tendsto (p,Q)).eventually hc))))
  obtain ⟨⟨p',Q'⟩,⟨hp,hq',hl',hr',hc'⟩,he,hf,hd⟩ := push_middle r h hn _ hne
  have hh (t) (ht : t ∈ Icc a b) := hst (a := (p',t)) ⟨hp,hsub t ht⟩
  obtain ⟨w,hw,hw'⟩ := split_three (hc' he) hm (hh a (left_mem_Icc.mpr hab.le)).2.2
    hq'.1 hq'.2 (fun t ht => (hh t ht).2.1) hl' hr' hf hd
  exact ⟨p',he,w,hw,fun i => ⟨(hh _ (hw' i).1).1,(hw' i).2⟩⟩

end CrossZero.Cusp
