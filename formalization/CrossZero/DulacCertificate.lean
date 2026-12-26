module

public import CrossZero.DulacDisk

@[expose] public section

/-! A signed inverse integrating factor need only be positive at one
point of each enclosing orbit. It may have zeros elsewhere in the plane. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
namespace Dulac

lemma contracts {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic f T)
    (hc : Continuous g) (hx : ∃ t, 0 < f t)
    (hd : ∀ t, ∃ d, HasDerivAt f d t ∧ g t * f t < d) :
    Real.exp (∫ t in 0..T, g t) < 1 := by
  let w := fun t => Real.exp (-(∫ r in (0:ℝ)..t, g r))
  have hw (t) : 0 < w t := Real.exp_pos _
  choose d h h' using hd
  have hder (t) : HasDerivAt (fun r => w r * f r) (w t * (d t - g t*f t)) t := by
    have he := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg.exp
    refine (he.mul (h t)).congr_deriv ?_
    simp only [w,Pi.neg_apply]
    ring
  have hm := strictMono_of_hasDerivAt_pos hder fun r => mul_pos (hw r) (sub_pos.mpr (h' r))
  obtain ⟨s,hs⟩ := hx
  obtain ⟨r,hr,he⟩ := hp.exists_mem_Ico hT s (-T)
  have hf : 0 < f 0 := by
    have ha : 0 < w 0 * f 0 := (mul_pos (hw r) (hs.trans_eq he)).trans
      (hm (show r < 0 by linarith [hr.2]))
    exact pos_of_mul_pos_right ha (hw _).le
  have hh := lt_of_mul_lt_mul_right (show w 0 * f 0 < w T * f 0 by
    simpa only [show f T = f 0 from by simpa using hp 0] using hm hT) hf.le
  simp only [w,intervalIntegral.integral_same,neg_zero,Real.one_lt_exp_iff,Real.exp_zero,
    neg_pos] at hh
  exact Real.exp_lt_one_iff.mpr hh

theorem exclude {X : QuadField} {a : Plane} {Γ : Orbit} {m : Plane → ℝ}
    (ht : (asField X).T (1,0) = 0) (he : X.eval a = 0) (ha : 0 < m a)
    (hc : ∀ γ : ℝ → Plane, ∀ t, HasDerivAt γ (X.eval (γ t)) t →
      γ t = a ∨ (∃ C : Orbit, IsPeriodicOrbit X C ∧ Surrounds C a ∧ γ t ∈ C) →
      ∃ d, HasDerivAt (m ∘ γ) d t ∧ X.div (γ t) * m (γ t) < d)
    (hw : ∀ C, IsPeriodicOrbit X C → Surrounds C a → ∃ z ∈ C, 0 < m z)
    (hΓ : IsPeriodicOrbit X Γ) (hs : Surrounds Γ a) : False := by
  have hcst : HasDerivAt (fun _ : ℝ => a) (X.eval a) 0 := he.symm ▸ hasDerivAt_const _ _
  obtain ⟨d,hd,hd'⟩ := hc _ _ hcst (Or.inl rfl)
  have hzero := hd.unique (hasDerivAt_const (0:ℝ) (m a))
  rw [hzero] at hd'
  have hneg : X.div a < 0 := neg_of_mul_neg_left hd' ha.le
  obtain ⟨T,hT,z,hz,hp,ho,hs',hμ⟩ := noncontracting ht he hneg hΓ hs
  obtain ⟨_,⟨s,rfl⟩,ht'⟩ := hw _ ho hs'
  exact hμ.not_gt (contracts (f := m ∘ z) (g := X.div ∘ z) hT (fun t => congrArg m (hp t))
    (X.continuous_div.comp (continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt))
    ⟨s,ht'⟩ fun t => hc z t (hz t) (.inr ⟨_,ho,hs',mem_range_self t⟩))

lemma reverse {X : QuadField} {Γ : Orbit} (h : IsPeriodicOrbit X Γ) :
    IsPeriodicOrbit ((-1:ℝ) • X) Γ := by
  obtain ⟨z,T,hT,hz,hp,rfl,t,ht⟩ := h
  refine ⟨fun s => z (-s),T,hT,fun s => ?_,fun s => ?_,?_, -t,by simpa using ht⟩
  · rw [QuadField.eval_smul]
    exact (hz (-s)).scomp s (hasDerivAt_id' s).neg
  · simpa [neg_add] using (hp (-(s+T))).symm
  ext u
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨-s,by simp⟩
  rintro ⟨s,rfl⟩
  exact ⟨-s,rfl⟩

lemma orient_iff {X : QuadField} {Γ : Orbit} {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    IsPeriodicOrbit (σ • X) Γ ↔ IsPeriodicOrbit X Γ := by
  rcases hs with rfl|rfl
  · simp
  exact ⟨fun h => by simpa [smul_smul] using reverse h,reverse⟩

end Dulac
end CrossZero
