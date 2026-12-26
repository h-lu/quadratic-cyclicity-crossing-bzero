module

public import CrossZero.DistanceOrient

@[expose] public section

/-! Three distinct high turns, with the outermost selected from the
given family.  Reversing time is allowed to depend on the field. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius

def heights (X : QuadField) (γ : Fin 3 → Orbit) (j : Fin 3) := Qmax (moved X (γ j))

def outer (X : QuadField) (γ : Fin 3 → Orbit) : Fin 3 :=
  Classical.choose (Finset.exists_max_image Finset.univ (heights X γ) Finset.univ_nonempty)

def largest (X : QuadField) (γ : Fin 3 → Orbit) := heights X γ (outer X γ)
def outerOrbit (X : QuadField) (γ : Fin 3 → Orbit) := moved X (γ (outer X γ))

lemma le_largest (X : QuadField) (γ : Fin 3 → Orbit) (j) :
    heights X γ j ≤ largest X γ :=
  (Finset.exists_max_image Finset.univ (heights X γ) Finset.univ_nonempty).choose_spec.2
    _ (Finset.mem_univ _)

lemma realize_row : ∀ᶠ X in 𝓝 (X_B 0),
    3 ≤ (normal X).n → Realization.Row (principal X) := by
  have ht : Tendsto (fun X => ((principal X).B,(principal X).k)) (𝓝 (X_B 0)) (𝓝 (0:ℝ × ℝ)) :=
    principal_limit.fst_nhds.prodMk_nhds principal_limit.snd_nhds.fst_nhds
  filter_upwards [principal_limit.eventually n_three,ht.eventually critical_side] with X hn he h
  have hm : 3 ≤ (principal X).n := by rw [principal,orient_n]; exact h
  have ha : (principal X).α ≠ 0 := by
    intro hh
    unfold Params.n bound at hm
    split_ifs at hm <;> grind
  exact ⟨lt_of_le_of_ne (orient_nonneg _) ha.symm,he.mp (hn hm),
    le_antisymm (bound_le_three _ _ _) hm⟩

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}
namespace Family
variable (s : Family F D Y Γ)
include s

lemma row : ∀ᶠ i in F, Realization.Row (principal (Y i)) := by
  obtain ⟨ρ,hr,h⟩ := projection_transport
  filter_upwards [s.mass hr,s.field.eventually h,s.field.eventually realize_row] with i hi he hh
  apply hh
  exact_mod_cast hi.trans he

lemma periodic : ∀ᶠ i in F, ∀ j, IsPeriodicOrbit (principal (Y i)).field (moved (Y i) (Γ i j)) := by
  filter_upwards [s.field.eventually normalized,s.cycles] with i h he j
  exact orient_periodic (h _ (he.2 j).1)

lemma high (M : ℝ) : ∀ᶠ i in F, ∀ j, M < heights (Y i) (Γ i) j := by
  have hM : 0 ≤ max 0 M := le_max_left _ _
  have hr := half_pos (captureRadius_pos hM)
  filter_upwards [s.in_tube hr,s.field.eventually normalized,s.cycles,
    (normal_tendsto.comp s.field).eventually Params.eventually_small,
    (chart_tendsto.comp s.field).eventually (action_small hr)] with i ht hn hc hp ha j
  have hx := hn _ (hc.2 j).1
  have hΓ : InTube H (captureRadius (max 0 M)) (affine (Radius.chart (Y i)) '' Γ i j) := by
    simpa only [add_halves,Function.comp_apply] using (ht j).push ha
  obtain ⟨_,Q,hQ,hz,_⟩ := capture hM hp hx hΓ
  rw [heights,moved_max]
  exact hx.above_iff.mp ⟨_,hz,by rw [q_upperTurn]; exact (le_max_right _ _).trans_lt hQ⟩

lemma distinct : ∀ᶠ i in F, Function.Injective (heights (Y i) (Γ i)) := by
  filter_upwards [s.cycles,s.periodic] with i hc hp j k hj
  exact hc.1 ((moved_inj _ ) ((hp j).eq_of_max (hp k) hj))

lemma roots : ∀ᶠ i in F, ∀ j, (principal (Y i)).root (heights (Y i) (Γ i) j) := by
  filter_upwards [s.high 64,s.periodic,(principal_limit.comp s.field).eventually
    Params.high_multiplicity] with i h hp hm j
  exact (hm _ (hp j) (h j)).1

lemma tall : Tendsto (fun i => largest (Y i) (Γ i)) F atTop := by
  exact tendsto_atTop.2 fun M => (s.high M).mono fun _ h => (h _).le

lemma outer_periodic : ∀ᶠ i in F, IsPeriodicOrbit (principal (Y i)).field (outerOrbit (Y i) (Γ i)) :=
  s.periodic.mono fun _ hp => hp _

end Family
end CrossZero.Distance
