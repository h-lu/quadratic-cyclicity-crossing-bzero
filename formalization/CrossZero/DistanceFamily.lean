module

public import CrossZero.TheoremTwentyFive
public import CrossZero.TheoremThree

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2

/-! Variable fields with three prescribed limit cycles.  The lower
bounds apply to arbitrary families, including unbounded ratios. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

def coeffDist (d : ℝ) (Y : QuadField) := ‖Y-X_B (-d)‖

def setDist (d : ℝ) (γ : Fin 3 → Orbit) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => cycleHausdorffDist (γ j) (chain d))

lemma le_setDist (d : ℝ) (γ : Fin 3 → Orbit) (j) :
    cycleHausdorffDist (γ j) (chain d) ≤ setDist d γ :=
  Finset.le_sup' (f := fun j => cycleHausdorffDist (γ j) (chain d)) (Finset.mem_univ j)

lemma setDist_le {d c : ℝ} {γ : Fin 3 → Orbit} (h : ∀ j, cycleHausdorffDist (γ j) (chain d) ≤ c) :
    setDist d γ ≤ c := Finset.sup'_le _ _ (fun j _ => h j)

lemma setDist_nonneg (d : ℝ) (γ : Fin 3 → Orbit) :
    0 ≤ setDist d γ := hausdorffDist_nonneg.trans (le_setDist d γ 0)

def trade (r : ℝ) := 1 - Real.sqrt ((1+Real.sqrt (2*r^2-1))/2)

/-- Eventual lower bounds for every strictly smaller number.
This includes the case of infinite lower limit. -/
def Lower {ι : Type*} (F : Filter ι) (f : ι → ℝ) (c : ℝ) :=
  ∀ a < c, ∀ᶠ i in F, a < f i

structure Family {ι : Type*} (F : Filter ι) (D : ι → ℝ) (Y : ι → QuadField)
    (Γ : ι → Fin 3 → Orbit) : Prop where
  positive : ∀ᶠ i in F, 0 < D i
  small : Tendsto D F (𝓝 0)
  field : Tendsto Y F (𝓝 (X_B 0))
  cycles : ∀ᶠ i in F, Function.Injective (Γ i) ∧ ∀ j, IsLimitCycle (Y i) (Γ i j)
  near : ∀ ε > 0, ∀ᶠ i in F, ∀ j, cycleHausdorffDist (Γ i j) H < ε

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}

namespace Family
variable (s : Family F D Y Γ)
include s

lemma restrict {L : Filter ι} (h : L ≤ F) : Family L D Y Γ :=
  ⟨s.positive.filter_mono h,s.small.mono_left h,s.field.mono_left h,
    s.cycles.filter_mono h,fun ε he => (s.near ε he).filter_mono h⟩

lemma right : Tendsto D F (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨s.small,s.positive⟩

lemma in_tube {ρ : ℝ} (hr : 0 < ρ) : ∀ᶠ i in F, ∀ j, InTube H ρ (Γ i j) := by
  filter_upwards [s.cycles,s.near _ hr] with i hi he j
  have hp := (hi.2 j).1
  exact inTube_of_hausdorffDist_lt nonempty_hemicycle isCompact_hemicycle
    (hp.nonempty.image _) ((periodicOrbit_isCompact hp).image continuous_poincareEmbed) (he j)

lemma mass {ρ : ℝ} (hr : 0 < ρ) : ∀ᶠ i in F, 3 ≤ N (Y i) H ρ := by
  classical
  filter_upwards [s.cycles,s.in_tube hr] with i hi he
  have hs : ∀ γ ∈ Finset.univ.image (Γ i), IsLimitCycle (Y i) γ ∧ InTube H ρ γ := by
    intro γ hγ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hγ
    exact ⟨hi.2 j,he j⟩
  refine le_iSup_of_le (Finset.univ.image (Γ i)) (le_iSup_of_le hs ?_)
  rw [Finset.sum_image hi.1.injOn]
  calc
    (3:ℕ∞) = ∑ _ : Fin 3, (1:ℕ∞) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => one_le_limitCycleMultiplicity (hi.2 j).1

lemma coeff_zero : Tendsto (fun i => coeffDist (D i) (Y i)) F (𝓝 0) := by
  simpa [Function.comp_def,coeffDist] using
    (s.field.sub (Radius.reference_limit.comp s.small)).norm

lemma radius_lower : ∀ᶠ i in F, Radius.Rall (D i) < coeffDist (D i) (Y i) := by
  obtain ⟨r,hr,h⟩ := Radius.exact_radii
  obtain ⟨ρ,hρ,hN⟩ := Radius.necessary
  let a := min r ρ
  have ha : 0 < a := lt_min hr hρ
  obtain ⟨b,hb,ht⟩ := h a ⟨ha,min_le_left _ _⟩
  filter_upwards [s.mass ha,s.field.eventually hN,s.right.eventually (Ioo_mem_nhdsGT hb)]
    with i hi hx hd
  have hf := (ht _ hd).2.1
  have hy : Y i ∈ Radius.three false a (D i) :=
    ⟨by simp [Radius.eligible],le_antisymm (hx a (min_le_right _ _)).1 hi⟩
  exact hf.2.2.2 _ (subset_closure hy) fun h' => hf.2.1 (h' ▸ hy)

end Family
end CrossZero.Distance
