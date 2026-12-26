module

public import CrossZero.DistanceCoeff

@[expose] public section

/-! Put the normalized family on the nonnegative tilt side, keeping
track of the exact map taking each original point to the oriented arc. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius Saddle

variable {p : Params} {γ : Orbit}

lemma periodic_reflection (hΓ : IsPeriodicOrbit p.field γ) :
    IsPeriodicOrbit (rev p).field (Params.reflect '' γ) := by
  obtain ⟨γ,T,hT,hd,hp,rfl,t,ht⟩ := hΓ
  let η := fun s => Params.reflect (γ (-s))
  refine ⟨η,T,hT,?_,?_,?_, -t,?_⟩
  · intro s
    have hs : HasDerivAt (fun r => γ (-r)) (((-1:ℝ) • p.field).eval (γ (-s))) s := by
      rw [QuadField.eval_smul]
      exact (hd (-s)).scomp s (hasDerivAt_id' s).neg
    simpa only [neg_neg,one_smul] using! reflect_deriv (p := p) (σ := -1) hs
  · intro s
    unfold η
    rw [show -(s+T) = -s-T by ring]
    exact congrArg Params.reflect (by simpa using (hp (-s-T)).symm)
  · ext w
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨-s,by simp [η]⟩
    · rintro ⟨s,rfl⟩
      exact ⟨_,mem_range_self (-s),rfl⟩
  · intro h'
    apply ht
    simpa [η,Params.reflect] using congrArg Params.reflect h'

def orient (p : Params) := if p.α < 0 then rev p else p

def turnSide (p : Params) (z : Plane) := if p.α < 0 then Params.reflect z else z

lemma orient_nonneg (p : Params) : 0 ≤ (orient p).α := by
  unfold orient
  split
  · exact neg_nonneg.mpr (le_of_lt ‹_›)
  exact not_lt.mp ‹_›

lemma orient_n (p : Params) : (orient p).n = p.n := by
  unfold orient
  split
  · exact UpperArc.Projection.rev_n _
  rfl

lemma orient_B (p : Params) : (orient p).B = p.B := by unfold orient; split <;> rfl
lemma orient_k (p : Params) : (orient p).k = p.k := by unfold orient; split <;> rfl
lemma orient_alpha (p : Params) : (orient p).α = |p.α| := by
  unfold orient
  split
  · exact (abs_of_neg ‹_›).symm
  exact (abs_of_nonneg (not_lt.mp ‹_›)).symm

lemma orient_periodic (hγ : IsPeriodicOrbit p.field γ) :
    IsPeriodicOrbit (orient p).field (turnSide p '' γ) := by
  unfold turnSide
  by_cases h : p.α < 0
  · simpa [orient,h] using periodic_reflection hγ
  simpa [orient,h] using hγ

lemma turn_twice (p : Params) (z : Plane) : turnSide p (turnSide p z) = z := by
  by_cases h : p.α < 0 <;> simp [turnSide,h,Params.reflect]

lemma turn_max (p : Params) (γ : Orbit) : Qmax (turnSide p '' γ) = Qmax γ := by
  unfold Qmax
  rw [Set.image_image,show (fun z => q (turnSide p z)) = q from by
    funext z; unfold turnSide; split <;> rfl]

def principal (X : QuadField) := orient (normal X)

def moved (X : QuadField) (γ : Orbit) := turnSide (normal X) '' (affine (Radius.chart X) '' γ)

lemma moved_inj (X : QuadField) : Function.Injective (moved X) :=
  (Function.LeftInverse.injective (turn_twice (normal X))).image_injective.comp
    (affine (Radius.chart X)).injective.image_injective

lemma moved_max (X : QuadField) (γ : Orbit) :
    Qmax (moved X γ) = Qmax (affine (Radius.chart X) '' γ) := turn_max _ _

lemma oriented_limit : Tendsto orient (𝓝 0) (𝓝 0) := by
  apply tendsto_def.mpr
  intro S hS
  filter_upwards [rev_origin.eventually hS,hS] with p hr hp
  change orient p ∈ S
  unfold orient
  split <;> assumption

lemma principal_limit : Tendsto principal (𝓝 (X_B 0)) (𝓝 0) :=
  oriented_limit.comp normal_tendsto

lemma normalized : ∀ᶠ X in 𝓝 (X_B 0),
    ∀ γ, IsPeriodicOrbit X γ → IsPeriodicOrbit (normal X).field (affine (Radius.chart X) '' γ) := by
  filter_upwards [build_chart,chart_tendsto.eventually conjugacy] with X h hc γ hg
  rw [h] at hc
  unfold normal
  rw [← hc.2]
  exact (QuadField.isPeriodicOrbit_pushforward hc.1).mpr hg

end CrossZero.Distance
