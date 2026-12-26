module

public import CrossZero.TripleAttain

@[expose] public section

/-! Theorem 2. The prescribed coordinates are retained before
passing from simple closing turns to periodic images. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
open Saddle

theorem Params.SimpleShots.reverse {p : Params} {n : ℕ} {M : ℝ}
    (h : p.SimpleShots n M) : (rev p).SimpleShots n M := by
  obtain ⟨Q,hi,hq⟩ := h
  refine ⟨Q,hi,fun i => ?_⟩
  obtain ⟨hm,⟨hr,hp,hf⟩,hd⟩ := hq i
  refine ⟨hm,⟨UpperArc.Peak.regular_rev hr,rev_passes hp,?_⟩,?_⟩
  · rw [Params.f,FR_eq,rev_rev,← FR_eq]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hf).symm
  rwa [rev_D,Pi.neg_apply,neg_ne_zero]

namespace Mixed

def reflectTriple (x : Space) : Space := (x.1,x.2.1,-x.2.2)

lemma bound_neg (B k α : ℝ) : bound B k (-α) = bound B k α := by
  simp [bound,kInf]
  rfl

lemma three_tilt {B k α : ℝ} (h : bound B k α = 3) : α ≠ 0 := by
  intro hz
  subst α
  simp [bound] at h
  split at h <;> contradiction

theorem triple_shots (M : ℝ) {A : Params → Prop} (ha : ∀ᶠ p in 𝓝 (0:Params), A p) :
    ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
      ∃ b δ, A (chosen x b δ) ∧ (chosen x b δ).SimpleShots 3 M := by
  have ht : Tendsto reflectTriple (𝓝 0) (𝓝 0) := by
    have h := (show Continuous reflectTriple by unfold reflectTriple;fun_prop).tendsto 0
    rwa [show reflectTriple 0 = 0 by ext <;> simp [reflectTriple]] at h
  filter_upwards [Realization.oriented M ha,
    ht.eventually (Realization.oriented M (rev_origin.eventually ha))] with x hp hm hn
  rcases (three_tilt hn).lt_or_gt with h|h
  · have h' : bound (reflectTriple x).1 (reflectTriple x).2.1 (reflectTriple x).2.2 = 3 :=
      (bound_neg ..).trans hn
    obtain ⟨b,δ,ha',hs⟩ := hm (neg_pos.mpr h) h'
    have he : rev (chosen (reflectTriple x) b δ) = chosen x (-b) (-δ) := by
      simp [rev,chosen,reflectTriple,Params.α,Params.δ,Params.B,Params.b,Params.k]
    exact ⟨-b,-δ,he ▸ ha',he ▸ hs.reverse⟩
  exact hp h hn

theorem triple : Triple := by
  intro ε hε
  obtain ⟨M,_,hv⟩ := Params.realizes_of_simple hε
  filter_upwards [triple_shots M ((small_free hε).and hv)] with x hx hn
  obtain ⟨b,δ,⟨⟨hb,hd⟩,hr⟩,hs⟩ := hx hn
  exact ⟨b,δ,hb,hd,hr _ hs⟩

theorem projection_sharp : ProjectionSharp := projectionSharp_iff_three.mpr triple

end Mixed

theorem theorem2 : Theorem2 :=
  Mixed.theorem2_iff_three.mpr ⟨UpperArc.Projection.high,Mixed.triple⟩

end CrossZero
