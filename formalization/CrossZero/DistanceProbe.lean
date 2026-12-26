module

public import CrossZero.DistanceScale

@[expose] public section

/-! A point on the increasing arc at an intermediate height.  The
comparison functions below are affine on the original phase plane. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {p : Params} {S : Orbit} {z : Plane} {h m Q u A : ℝ}

structure Probe (p : Params) (S : Orbit) (Q u : ℝ) (z : Plane) : Prop where
  mem : z ∈ S
  level : q z = u
  rising : 0 < speed p.δ z
  segment : ∃ (γ : ℝ → Plane) (t T : ℝ), t < T ∧ γ t = z ∧ γ T = upperTurn p.δ Q ∧
    (∀ r, HasDerivAt γ (p.field.eval (γ r)) r) ∧ ∀ r ∈ Ioo t T, q (γ r) ∈ Icc u Q

lemma probe_exists (hp : StrictAntiOn p.revG (Icc 0 (1/4))) (hS : IsPeriodicOrbit p.field S)
    (hQ : Qmax S = Q) (hu : 4 < u) (ht : u < Q) : ∃ z, Probe p S Q u z := by
  have hz : 0 < Qmax S := by linarith
  have hpos := hS.q_pos_of_high (hS.above_iff.mpr hz)
  obtain ⟨γ,T,m,hγ⟩ := exists_upperStart hS hpos
  have hmin := Params.low_min hp hS hpos (hγ.1.mem _) hγ.extrema.1
  obtain ⟨w,hw,he,hm⟩ := hS.max_spec
  have hq : q (γ 0) = Q :=
    (le_antisymm (hm (hγ.1.mem _)) (hγ.extrema.2 hw)).trans (he.trans hQ)
  obtain ⟨_,_,r,hr,_,hq',_,hs,_⟩ := hγ.times (hmin.trans hu) (ht.trans_eq hq.symm)
  refine ⟨γ r,hγ.1.mem _,hq',hs,γ,r,T,hr.2,rfl,?_,hγ.1.2.1,fun s hs' => ?_⟩
  · rw [hγ.1.at_period,eq_upperTurn hS (hγ.1.mem _) hγ.extrema.2,hq]
  have hr' := hγ.2.2.2.2.2.monotoneOn
  have hs'' : s ∈ Icc m T := ⟨(hr.1.trans hs'.1).le,hs'.2.le⟩
  refine ⟨hq'.symm.trans_le (hr' ⟨hr.1.le,hr.2.le⟩ hs'' hs'.1.le),?_⟩
  exact (hγ.extrema.2 (hγ.1.mem s)).trans_eq hq

def line (h m : ℝ) (z : Plane) := h*z.1-m*(h^2*q z)
def slope (p : Params) (h m : ℝ) (z : Plane) :=
  h*(p.field.eval z).1 - m*(h^2*(p.field.eval z).2)

lemma line_deriv {γ : ℝ → Plane} {t : ℝ} (hd : HasDerivAt γ (p.field.eval (γ t)) t)
    (h m : ℝ) : HasDerivAt (fun t => line h m (γ t)) (slope p h m (γ t)) t :=
  ((deriv_x hd).const_mul h).sub ((((Radius.secondD hd).const_add 1).const_mul (h^2)).const_mul m)

lemma Probe.upper (hz : Probe p S Q u z) (he : line h m (upperTurn p.δ Q) < A)
    (hs : ∀ w, q w ∈ Icc u Q → line h m w = A → 0 < slope p h m w) :
    line h m z ≤ A := by
  obtain ⟨γ,t,T,ht,rfl,hT,hd,hq⟩ := hz.segment
  by_contra! hn
  obtain ⟨r,hr,hr',hn'⟩ := Chords.descending (f := fun t => line h m (γ t))
    (g := fun t => slope p h m (γ t)) (fun t => line_deriv (hd t) _ _) ht hn (by rwa [hT])
  exact hn'.not_gt (hs _ (hq _ hr) hr')

lemma Probe.lower (hz : Probe p S Q u z) (he : A < line h m (upperTurn p.δ Q))
    (hs : ∀ w, q w ∈ Icc u Q → line h m w = A → slope p h m w < 0) :
    A ≤ line h m z := by
  obtain ⟨γ,t,T,ht,rfl,hT,hd,hq⟩ := hz.segment
  by_contra! hn
  obtain ⟨r,hr,hr',hn'⟩ := Chords.descending (f := fun t => -line h m (γ t))
    (g := fun t => -slope p h m (γ t)) (fun t => (line_deriv (hd t) _ _).neg) ht
      (neg_lt_neg hn) (by rw [hT]; exact neg_lt_neg he)
  exact (neg_nonpos.mp hn').not_gt (hs _ (hq _ hr) (neg_inj.mp hr'))

end CrossZero.Distance
