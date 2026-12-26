module

public import CrossZero.DistanceWalls

@[expose] public section

/-! Points on the specified outer orbit and control of their rescaled
abscissae. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius
def size (X : QuadField) := scale (principal X)

def sample (c : ℝ) (X : QuadField) (γ : Fin 3 → Orbit) : Plane :=
  Classical.epsilon (Probe (principal X) (outerOrbit X γ) (largest X γ) (c/size X))

def abscissa (c : ℝ) (X : QuadField) (γ : Fin 3 → Orbit) := size X*(sample c X γ).1

variable {c : ℝ}
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}
namespace Family
variable (s : Family F D Y Γ)
include s

lemma size_zero : Tendsto (fun i => size (Y i)) F (𝓝 0) :=
  scale_limit.comp (principal_limit.comp s.field)

lemma size_pos : ∀ᶠ i in F, 0 < size (Y i) := s.row.mono fun _ h => scale_pos h

lemma joint : Tendsto (fun i => (principal (Y i),largest (Y i) (Γ i))) F
    ((𝓝 0) ×ˢ atTop) := (principal_limit.comp s.field).prodMk s.tall

lemma at_sample (hc : 0 < c) : ∀ᶠ i in F, Probe (principal (Y i)) (outerOrbit (Y i) (Γ i))
    (largest (Y i) (Γ i)) (c/size (Y i)) (sample c (Y i) (Γ i)) := by
  have hl : Tendsto (fun i => 4*size (Y i)) F (𝓝 0) := by
    simpa using s.size_zero.const_mul 4
  have hv : Tendsto (fun i => c*size (Y i)) F (𝓝 0) := by
    simpa using s.size_zero.const_mul c
  filter_upwards [s.size_pos,hl.eventually (gt_mem_nhds hc),
    hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    s.scaled_lower (by norm_num : (0:ℝ) < 1/2) (by norm_num),s.outer_periodic,
    (principal_limit.comp s.field).eventually Params.eventually_revG] with i hh ht hu he hp hr
  change 1-1/2 < size (Y i)^2*largest (Y i) (Γ i) at he
  apply Classical.epsilon_spec
  refine probe_exists hr hp rfl ((lt_div_iff₀ hh).mpr ht) ?_
  rw [div_lt_iff₀ hh]
  apply lt_of_mul_lt_mul_right _ hh.le
  linarith

lemma sample_upper (hc : 0 < c) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ i in F, abscissa c (Y i) (Γ i) < a := by
  obtain ⟨A,hA,hA'⟩ := exists_between ha
  have ht : Tendsto (fun i => A+c*size (Y i)/2) F (𝓝 A) := by
    simpa using ((s.size_zero.const_mul c).div_const 2).const_add A
  filter_upwards [s.joint.eventually (upper_wall hc hA),s.row,s.at_sample hc,
    s.roots,ht.eventually (gt_mem_nhds hA')] with i h hp hz hr he
  exact (h hp (hr (outer _ _)).1 _ _ hz).trans_lt he

lemma sample_lower (hc : 0 < c) {a : ℝ} (ha : a < 0) :
    ∀ᶠ i in F, a < abscissa c (Y i) (Γ i) := by
  have hd : Tendsto (fun i => (principal (Y i)).δ) F (𝓝 0) :=
    (principal_limit.comp s.field).snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have ht : Tendsto (fun i => -(size (Y i)^2*(principal (Y i)).δ)) F (𝓝 0) := by
    simpa using ((s.size_zero.pow 2).mul hd).neg
  filter_upwards [s.at_sample hc,s.size_pos,
    ht.eventually (lt_mem_nhds (mul_neg_of_pos_of_neg hc ha))] with i hz hh he
  have hu := hz.rising
  rw [speed,hz.level] at hu
  have h := mul_pos (sq_pos_of_pos hh) hu
  field_simp [hh] at h
  apply lt_of_mul_lt_mul_left _ hc.le
  unfold abscissa
  nlinarith

lemma sample_height (hc : 0 < c) :
    Tendsto (fun i => size (Y i)*(sample c (Y i) (Γ i)).2) F (𝓝 c) := by
  have ht : Tendsto (fun i => c-size (Y i)) F (𝓝 c) := by simpa using s.size_zero.const_sub c
  apply ht.congr'
  filter_upwards [s.at_sample hc,s.size_pos] with i hz hh
  have he := hz.level
  unfold q at he
  rw [eq_div_iff hh.ne'] at he
  linarith

end Family
end CrossZero.Distance
