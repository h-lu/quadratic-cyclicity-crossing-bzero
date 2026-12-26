module

public import CrossZero.DistanceLatitude

@[expose] public section

/-! Apply the spherical limits both at the highest turn and at the
oblique point selected on the same true orbit. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

def summit (X : QuadField) (γ : Fin 3 → Orbit) :=
  upperTurn (principal X).δ (largest X γ)
def summitPoint (X : QuadField) (γ : Fin 3 → Orbit) := disc X (summit X γ)
def sidePoint (c : ℝ) (X : QuadField) (γ : Fin 3 → Orbit) := disc X (sample c X γ)

variable {c x : ℝ}
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}
namespace Family
variable (s : Family F D Y Γ)
include s

lemma summit_dir :
    Direction F (fun i => summitPoint (Y i) (Γ i)) (fun i => (largest (Y i) (Γ i))⁻¹) 0 1 := by
  have hQ := s.tall.eventually (eventually_gt_atTop 0)
  have ht := tendsto_inv_atTop_zero.comp s.tall
  have hd : Tendsto (fun i => (principal (Y i)).δ) F (𝓝 0) :=
    (principal_limit.comp s.field).snd_nhds.snd_nhds.snd_nhds.snd_nhds
  apply disc_limit s.field ht (hQ.mono fun i hi => inv_pos.mpr hi) one_pos
  apply Tendsto.prodMk_nhds
  · simpa [Function.comp_def,summit,upperTurn,div_eq_mul_inv] using ht.mul (hd.neg.mul ht)
  · have h := ht.const_sub 1
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hQ] with i hi
    simp only [smul_eq_mul,summit,upperTurn,Function.comp_apply]
    field_simp

lemma summit_info :
    Tendsto (fun i => alt (summitPoint (Y i) (Γ i))*largest (Y i) (Γ i)) F (𝓝 1) ∧
    Tendsto (fun i => lat (mate (D i) (summitPoint (Y i) (Γ i)))) F (𝓝 1) ∧
    ∀ᶠ i in F, dist (summitPoint (Y i) (Γ i)) (mate (D i) (summitPoint (Y i) (Γ i))) ≤
      setDist (D i) (Γ i) := by
  have he := s.paired (w := fun i => summit (Y i) (Γ i))
    (s.outer_periodic.mono fun i hi => hi.upper_mem rfl)
  have hh := s.summit_dir
  have h₁ := (hh.chain one_pos s.max_zero he).1
  exact ⟨by simpa [length,div_inv_eq_mul] using hh.scale,by simpa [length,summitPoint] using h₁,he⟩

lemma side_info (hc : 0 < c) (hx : 0 ≤ x)
    (ht : Tendsto (fun i => abscissa c (Y i) (Γ i)) F (𝓝 x)) :
    Tendsto (fun i => alt (sidePoint c (Y i) (Γ i))/size (Y i)) F (𝓝 (1/length x c)) ∧
    Tendsto (fun i => alt (mate (D i) (sidePoint c (Y i) (Γ i)))/Real.sqrt (D i)) F
      (𝓝 (x/length x c)) ∧
    ∀ᶠ i in F, dist (sidePoint c (Y i) (Γ i)) (mate (D i) (sidePoint c (Y i) (Γ i))) ≤
      setDist (D i) (Γ i) := by
  have he := s.paired (w := fun i => sample c (Y i) (Γ i))
    ((s.at_sample hc).mono fun i hi => hi.mem)
  have hh : Direction F (fun i => sidePoint c (Y i) (Γ i)) (fun i => size (Y i)) x c :=
    disc_limit s.field s.size_zero s.size_pos hc (ht.prodMk_nhds (s.sample_height hc))
  exact ⟨hh.scale,hh.chain_scaled hc hx s.max_zero he s.small s.positive
    (Eventually.of_forall fun _ => mate_mem _ _),he⟩

end Family
end CrossZero.Distance
