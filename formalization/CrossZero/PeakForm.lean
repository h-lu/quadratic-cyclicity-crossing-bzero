module

public import CrossZero.ThreeShape
public import CrossZero.PeakFactors

@[expose] public section

/-! The three-term function and the increasing test in the
actual time coordinate for a single field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

def Hform (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (s : ℝ)
    (A C : ℝ → ℝ) :=
  Three.form J (exponent g (revZ z)) (exponent f z) s (scaleD c z)
    (f.endpoint z) (g.endpoint (revZ z)) A C

def Htest (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (s : ℝ)
    (A C : ℝ → ℝ) :=
  Three.turnTest J (exponent g (revZ z)) (exponent f z) s A C

lemma pow_time (f : Shot w c v a J) (z : Zoom) {t : ℝ} (ht : 0 < t) :
    f.powZ (atTime z t) = Three.power J (exponent f z) t := by
  rw [Shot.powZ,Frame.weight,max_eq_left (show 0 ≤ (zoom (atTime z t)).2 from ht.le)];rfl

lemma Hform_eq (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (s : ℝ)
    (A C : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    Hform f g z s A C t =
      threeN f g (atTime z t) s (A t) (C t)/f.powZ (atTime z t) := by
  rw [Hform,Three.form,threeN,pow_time f z ht,show revZ (atTime z t) = atTime (revZ z) t
    from rfl,pow_time g (revZ z) ht]
  rfl

lemma at_zero_ne {G L R : ℝ} (h : Polar G L R) : L ≠ 0 ∨ R ≠ 0 := by
  by_contra! hn
  rw [hn.1,hn.2] at h
  exact (h.1 le_rfl le_rfl).not_ge (h.2 le_rfl le_rfl).le

structure ShapeAt (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom)
    (H T : ℝ → ℝ) (t : ℝ) : Prop where
  pos : 0 < T t
  rise : 0 < deriv T t
  slope : ∃ e > 0, HasDerivAt H (e*f.endpoint z*(T t-scaleD c z*g.endpoint (revZ z))) t
  neg : 0 < z.1 → f.endpoint z ≤ 0 → 0 ≤ g.endpoint (revZ z) →
    (f.endpoint z ≠ 0 ∨ g.endpoint (revZ z) ≠ 0) → H t < 0
  plus : 0 < z.1 → 0 ≤ f.endpoint z → g.endpoint (revZ z) ≤ 0 →
    (f.endpoint z ≠ 0 ∨ g.endpoint (revZ z) ≠ 0) → 0 < g.reduced (revZ (atTime z t)) → 0 < H t
  factor : ∃ U : ℝ → ℝ, 0 < U t ∧ DifferentiableAt ℝ U t ∧
    ∀ᶠ r in 𝓝 t, numerator f g (atTime z r) = U r*H r

lemma inside_interval {P : ι × ℝ → Prop} (h : ∀ᶠ y in Inside F, P y) :
    ∃ ε > 0, ∀ᶠ i in F, ∀ t ∈ Ioo 0 ε, P (i,t) := by
  obtain ⟨s,hs,u,hu,he⟩ := mem_prod_iff.mp h
  obtain ⟨ε,hε,hj⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  exact ⟨ε,hε,Eventually.mono (eventually_mem_set.mpr hs) fun i hi t ht =>
    he (a := (i,t)) ⟨hi,hj ht⟩⟩

lemma inside_near {P : ι × ℝ → Prop} (h : ∀ᶠ y in Inside F, P y) :
    ∀ᶠ y in Inside F, ∀ᶠ t in 𝓝 y.2, P (y.1,t) := by
  obtain ⟨ε,hε,he⟩ := inside_interval h
  filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually (Ioo_mem_nhdsGT hε)]
    with y hy ht
  exact (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono fun t h => hy t h

end CrossZero.UpperArc.Peak
