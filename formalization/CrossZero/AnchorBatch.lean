module

public import CrossZero.AnchorRoot

@[expose] public section

/-! Arbitrary small-coefficient, high triple points on the reference
path approach the finite upper saddle on exactly the scale h. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}
variable {U : Ultrafilter ℝ} {Y : ℝ → Space}

def fields (Y : ℝ → Space) (h : ℝ) := chosen (anchor h) (Y h).1 (Y h).2.1
def heights (Y : ℝ → Space) (h : ℝ) := (Y h).2.2

lemma anchor_limit : Tendsto anchor (𝓝[>] 0) (𝓝 0) := by
  have ht : Continuous anchor := by unfold anchor;fun_prop
  simpa [show anchor 0 = 0 by simp [anchor]] using
    (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

lemma batch (r : Cutoffs ε M) (hu : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (hy : ∀ᶠ h in (U : Filter ℝ), InRange ε M (anchor h) (Y h)) :
    Batch (U : Filter ℝ) (fields Y) (heights Y) := by
  have hr : ∀ᶠ h in (U : Filter ℝ), Realization.Row (fields Y h) :=
    (anchor_near.filter_mono hu).mono fun _ hi => hi _ _
  have hi (d m : ℝ) (hd : 0 < d) (hm : 0 < m) :
      ∀ᶠ h in (U : Filter ℝ), ‖fields Y h‖ < d ∧ m < heights Y h := by
    filter_upwards [hy,hr,(anchor_limit.mono_left hu).eventually (close_all hd hm)]
      with h hh he hc
    exact hc _ _ rfl (r.pos.trans hh.2.1) (r.regular _ _ hh.1.le hh.2.1.le he hh.2.2).1
  refine ⟨?_,?_,hr,hy.mono fun _ hh => hh.2.2⟩
  · apply Metric.tendsto_nhds.mpr
    intro d hd
    simpa only [dist_zero_right] using (hi d 1 hd one_pos).mono fun _ hh => hh.1
  apply tendsto_atTop.mpr
  intro m
  exact (hi 1 (max m 1) one_pos (lt_max_of_lt_right one_pos)).mono
    fun _ hh => (le_max_left ..).trans hh.2.le

lemma finite (s : Batch (U : Filter ℝ) (fields Y) (heights Y)) :
    Limit (U : Filter ℝ) (fields Y) id (heights Y) 1 := by
  have hp : ∀ᶠ h in (U : Filter ℝ), 0 < h := s.row.mono fun _ hi => hi.pos
  have ht : Tendsto (fun h => (fields Y h).α / id h) (U : Filter ℝ) (𝓝 1) :=
    tendsto_const_nhds.congr' (hp.mono fun _ hi => (div_self hi.ne').symm)
  have hk : Tendsto (fun h => (fields Y h).k / id h ^ 2) (U : Filter ℝ) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp] with h hh
    change -1 = -h^2/h^2
    rw [neg_div,div_self (sq_pos_of_pos hh).ne']
  rcases s.select with ⟨a,e⟩|e
  · have he : negScale (fields Y) =ᶠ[(U : Filter ℝ)] id := by
      filter_upwards [hp] with h hh
      change Real.sqrt (-(-h^2)) = h
      rw [neg_neg,Real.sqrt_sq hh.le]
    have hv : Tendsto id (U : Filter ℝ) (𝓝 0) := e.small.congr' he
    exact ⟨s.field,hv,hp,ht,hk,e.height.congr' (he.mono fun _ hh => by rw [hh])⟩
  have hx : (-1:ℝ) = 0 := tendsto_nhds_unique hk e.force
  norm_num at hx

lemma size (s : Batch (U : Filter ℝ) (fields Y) (heights Y)) :
    ∃ β, Sizes (U : Filter ℝ) (fields Y) id id 1 β 0 := by
  obtain ⟨L,m,β,γ,q⟩ := s.sizes (Or.inl ⟨_,finite s⟩)
  have he : γ = 0 := tendsto_nhds_unique_of_eventuallyEq q.second tendsto_const_nhds
    (Eventually.of_forall fun _ => zero_div _)
  rcases q.cases with ⟨rfl,rfl⟩|⟨_,h,_⟩
  · exact ⟨β,he ▸ q⟩
  exact (zero_ne_one (he.symm.trans h)).elim

end CrossZero.Cusp.Anchor
