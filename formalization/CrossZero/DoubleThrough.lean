module

public import CrossZero.DoubleSigned

@[expose] public section

/-! Compose actual passages at a common turn. A propagation
statement can be used before classifying the scale, after
selecting a bounded scale, or on the outer scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+2)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
open Center
open Peak (atTime adjustTime)
variable {h : Patch d b v e} {z : Zoom} {A G : ℝ}
variable {ι : Type*} {F : Filter ι} {X : ι → Data} {P : ι → Params} {H U₀ : ι → ℝ}
  {γ : ℝ} {Z : ι → Zoom}
open Peak (family sampled)
variable (s₀ : Escape F P H U₀ 2 1)

inductive Mode
  | drift
  | finite
  | outer

def Mode.valid (σ : Mode) (F : Filter ι) (P : ι → Params) (H : ι → ℝ) : Prop :=
  match σ with
  | .drift => True
  | .finite => ∃ β γ : ℝ, Tendsto (fun i => (P i).b/H i) F (𝓝 β) ∧
       Tendsto (fun i => (P i).B/(H i)^2) F (𝓝 γ) ∧
       ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect
  | .outer => ∃ (L : ι → ℝ) (β : ℝ), FarScale F P H L β

def Mode.carry (σ : Mode) (p : Params) (l r : ℝ) : Prop :=
  match σ with
  | .drift => True
  | .finite => Peak.Prefix (p.D 1) p.signedPhase r → Peak.Prefix (p.D 1) p.signedPhase l
  | .outer => Peak.Prefix (p.D 1) p.signedPhase l

def Through (σ : Mode) (p : Params) (m l r : ℝ) :=
  p.passes l → p.openTurn l ∧ p.openTurn r ∧
    (p.f l = 0 → |p.δ| ≤ m*p.phaseDefect) ∧ σ.carry p l r

variable {σ : Mode}

lemma Through.trans {p : Params} (h : Through σ p m l t) (k : Through σ p m t r) :
    Through σ p m l r := by
  intro hp
  obtain ⟨ho,ht,hd,hs⟩ := h hp
  obtain ⟨_,hr,_,hu⟩ := k ht.passes
  refine ⟨ho,hr,hd,?_⟩
  cases σ with
  | drift => trivial
  | finite => exact fun h => hs (hu h)
  | outer => exact hs

lemma window {D : ι × ℝ → Prop} (hd : ∀ᶠ y in F ×ˢ 𝓝 e, D y) :
    ∃ ε > 0, ∀ᶠ i in F, ∀ t ∈ Ioo (e-ε) (e+ε), D (i,t) := by
  obtain ⟨s,hs,u,hu,he⟩ := mem_prod_iff.mp hd
  obtain ⟨ε,hε,hj⟩ := (nhds_basis_Ioo_pos e).mem_iff.mp hu
  exact ⟨ε,hε,Eventually.mono (eventually_mem_set.mpr hs) fun i hi t ht =>
    he (a := (i,t)) ⟨hi,hj ht⟩⟩

def Patch.q (h : Patch d b v e) (H : ι → ℝ) (P : ι → Params) (i : ι) (t : ℝ) :=
  h.level (Escape.coord c H P i t)

namespace Test
variable (j : Test h f)
include j s₀

lemma transfer (hs : σ.valid F P H) :
    ∃ ε > 0, ∀ᶠ i in F, ∀ l r, e-ε < l → r < e+ε → l ≤ r →
      (∀ t ∈ Icc l r, h.live (Escape.coord c H P i t)) →
      (∀ t ∈ Icc l r, (P i).openTurn (h.q H P i t)) →
      (∀ t ∈ Icc l r, ∃ d < 0, HasDerivAt (h.q H P i) d t) →
      σ.carry (P i) (h.q H P i l) (h.q H P i r) := by
  cases σ with
  | drift => exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ => trivial⟩
  | outer =>
    obtain ⟨L,β,hL⟩ := hs
    obtain ⟨hu,hv⟩ := j.outward s₀ hL
    obtain ⟨ε,hε,he⟩ := window hv
    refine ⟨ε,hε,?_⟩
    filter_upwards [hu,he] with i hi hh l r hl hr hle hm ho _
    have ht := left_mem_Icc.mpr hle
    have hn := hh l ⟨hl,hle.trans_lt hr⟩ (hm l ht) (ho l ht)
    exact ⟨fun _ hh => (hn.not_ge hh).elim,fun hh => (hi.not_ge hh).elim⟩
  | finite =>
    obtain ⟨β,γ,hb,hg,hd⟩ := hs
    obtain ⟨A,C,R,ht,hv⟩ := j.bounded_test s₀ hb hg hd
    obtain ⟨ε,hε,he⟩ := window hv
    refine ⟨ε,hε,?_⟩
    filter_upwards [ht,he] with i hi hh l r hl hr hle hm ho hq hp
    apply Peak.Prefix.decreasing (q := h.q H P i) (R := R i) (A := A i) hle hp
      (fun t ht => ((ho t ht).D_smooth 1).here.differentiableAt (by simp)) hq hi
    intro t ht
    have hu := hh t (Icc_subset_Ioo hl hr ht)
    exact ⟨hu.1,hu.2 (hm t ht) (ho t ht)⟩

end Test
end CrossZero.UpperArc.Double
