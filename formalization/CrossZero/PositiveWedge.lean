module

public import CrossZero.EquatorClassify
public import CrossZero.WindowCount

@[expose] public section

/-! A positive-coefficient sector with no height restriction.
An ultrafilter either sees a finite product band or escapes in the
scale sqrt(k), without any assumption on the two lower ratios. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q : ℝ} {p : Params} {U : Ultrafilter ι}

def Wedge (A : ℝ) (p : Params) := 0 ≤ p.k ∧ |p.α| ≤ A*Real.sqrt p.k

lemma Wedge.flip (h : Wedge A p) : Wedge A (rev p) := by
  refine ⟨h.1,?_⟩
  change |-p.α| ≤ A*Real.sqrt p.k
  rw [abs_neg];exact h.2

lemma Wedge.band (hA : 0 ≤ A) (h : Wedge A p) (hq : 0 < Q) (hK : p.k*Q ≤ T) :
    Band (max T (A*Real.sqrt T)) 1 p Q := by
  refine ⟨le_trans ?_ (le_max_right _ _),by rw [neg_add_cancel];exact mul_nonneg h.1 hq.le,
    hK.trans (le_max_left ..)⟩
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_right h.2 (Real.sqrt_nonneg _)).trans ?_
  rw [mul_assoc,← Real.sqrt_mul h.1]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK) hA

lemma unbounded_or_cap (u : ι → ℝ) (U : Ultrafilter ι) :
    Tendsto u (U : Filter ι) atTop ∨ ∃ M : ℝ, ∀ᶠ i in (U : Filter ι), u i ≤ M := by
  by_cases hh : Tendsto u (U : Filter ι) atTop
  · exact Or.inl hh
  rw [tendsto_atTop] at hh
  obtain ⟨t,ht⟩ := not_forall.mp hh
  exact Or.inr ⟨t,(Ultrafilter.eventually_not.mpr ht).mono fun _ hi => (lt_of_not_ge hi).le⟩

lemma Wedge.select (hA : 0 ≤ A) (hp : Tendsto P (U : Filter ι) (𝓝 0))
    (hu : Tendsto u (U : Filter ι) atTop) (hw : ∀ᶠ i in (U : Filter ι), Wedge A (P i)) :
    (∃ a k, Finite (U : Filter ι) P (fun i => inverse (u i)) u a k 1) ∨
    ∃ a, |a| ≤ A ∧ Escape (U : Filter ι) P (fun i => Real.sqrt (P i).k) u a 1 := by
  have hh := hu.eventually (eventually_gt_atTop 0)
  rcases unbounded_or_cap (fun i => (P i).k*u i) U with ht|⟨t,ht⟩
  · have hk : Tendsto (fun i => (P i).k) (U : Filter ι) (𝓝 0) := hp.snd_nhds.fst_nhds
    have h₁ : ∀ᶠ i in (U : Filter ι), 0 < Real.sqrt (P i).k :=
      ((ht.eventually (eventually_gt_atTop 0)).and hh).mono fun _ hi =>
        Real.sqrt_pos_of_pos (pos_of_mul_pos_left hi.1 hi.2.le)
    have h₂ : ∀ᶠ i in (U : Filter ι), (P i).α/Real.sqrt (P i).k ∈ Icc (-A) A := by
      filter_upwards [hw,h₁] with i hi hj
      apply abs_le.mp
      rw [abs_div,abs_of_pos hj,div_le_iff₀ hj]
      exact hi.2
    obtain ⟨a,ha,ha'⟩ := ultra_limit isCompact_Icc h₂
    refine Or.inr ⟨a,abs_le.mpr ha,hp,by simpa using hk.sqrt,h₁,ha',?_,?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw,h₁] with i hi hj
      rw [Real.sq_sqrt hi.1,div_self (Real.sqrt_pos.mp hj).ne']
    exact ht.congr' (hw.mono fun _ hi => by simp only [Real.sq_sqrt hi.1])
  exact Or.inl (Band.finite (C := max t (A*Real.sqrt t)) one_pos hp hu
    ((hw.and (hh.and ht)).mono fun _ hi => hi.1.band hA hi.2.1 hi.2.2))

end CrossZero.UpperArc
