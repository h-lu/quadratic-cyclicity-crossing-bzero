module

public import CrossZero.CuspTerminals

@[expose] public section

/-! Passing the two tests to an inner limit. At the turn use equality.
At slightly earlier high turns use the orientation of the zero curve. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc Realization
variable {K : Set BasePoint} {N n : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}

variable {Y R S G H : Foot → ℝ}

lemma Inner.probe_limit [NeBot I] (s : Inner I A w z M)
    (hp : Probe W c v Y R S G H z)
    (hh : ContinuousAt H (zoom z)) (hf : UpperArc.field c z = w.1)
    (he : ∀ᶠ u in I, H (zoom (A u)) = level u ∧ UpperArc.field c (A u) = u.1 ∧
      Probe W c v Y R S G H (A u))
    (ho : ClearPath b c ((zoom z).1,Y (zoom z)) ∨
      ClearPath b c ((zoom z).1.flip,R (UpperArc.swap (zoom z)))) : Retained w := by
  have ht := hp.test_c.tendsto.comp (((zoom_c (s := 1)).continuous.tendsto _).comp s.index)
  have h₀ : signTest W c v Y R S G (zoom z) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    filter_upwards [s.solutions,he] with u hu ⟨h₁,h₂,h₃⟩
    have hj : Triple (UpperArc.field c (A u)) (H (zoom (A u))) := by
      rw [h₁,h₂];exact hu.2.2
    exact (h₃.sign hj.1).2.mp hj.2.2.1
  have h' := hp.at_zero h₀ ho
  rw [hf] at h'
  exact s.retain_chart hh (he.mono fun _ hi => hi.1) h'

def cutPoint (A : Record → Zoom) (t : ℝ) (u : Record) := Peak.atTime (A u) t
lemma Inner.cut [NeBot I] (s : Inner I A w z M) (t : ℝ) :
    Tendsto (cutPoint A t) I (𝓝 (Peak.atTime z t)) :=
  ((Peak.atTime_c (n := 1)).continuous.tendsto (z,t)).comp
    (s.index.prodMk_nhds tendsto_const_nhds)

def Prior (c : ℝ) (H : Foot → ℝ) (M : ℝ) (u : Record) (z : Zoom) :=
  UpperArc.field c z = u.1 ∧ M < H (zoom z) ∧ H (zoom z) < level u ∧
    OpenSpan u.1 (H (zoom z)) (level u)

lemma Inner.prior_limit [NeBot I] (s : Inner I A w z M)
    (hp : Probe W c v Y R S G H (Peak.atTime z t))
    (he : ∀ᶠ u in I, Prior c H M u (cutPoint A t u) ∧
      Probe W c v Y R S G H (cutPoint A t u))
    (ho : ClearPath b c ((zoom (Peak.atTime z t)).1.flip,
      R (UpperArc.swap (zoom (Peak.atTime z t))))) :
    (UpperArc.field c z).openTurn (H (zoom (Peak.atTime z t))) ∧
      0 ≤ (UpperArc.field c z).D 1 (H (zoom (Peak.atTime z t))) := by
  have ht := hp.test_c.tendsto.comp (((zoom_c (s := 1)).continuous.tendsto _).comp (s.cut t))
  apply hp.early _ ho
  apply ge_of_tendsto ht
  filter_upwards [s.before,he] with u hu ⟨⟨h₁,h₂,h₃,h₄⟩,hj⟩
  have hh := hu _ h₂ h₃ h₄
  have hv := h₄.left
  rw [← h₁] at hv hh
  exact (hj.sign hv).1.mp hh.le

end CrossZero.Cusp
