module

public import CrossZero.PeakExponent

@[expose] public section

/-! Mixed-term reduction at an arbitrary asymmetry scale.
In the larger bottom scale both endpoint coefficients tend to one. -/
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


def ScaledMixed (F : Filter ι) (Z : ι → Zoom) (ρ : ι → ℝ)
    (f : Shot w c v a J) (g : Shot w c v (-a) J) :=
  ∃ e₁ e₂ : ι → ℝ → ℝ, (∃ l, Lift F 2 e₁ l) ∧ (∃ r, Lift F 2 e₂ r) ∧
    ∀ᶠ y in Inside F, mixed f g (sampled Z y) =
      (g.endpoint (revZ (Z y.1))-f.endpoint (Z y.1))*e₁ y.1 y.2 +
      ρ y.1 * f.endpoint (Z y.1) * e₂ y.1 y.2

lemma end_value (hd : p.δ = 0) (hk : p.k = -1) (f : Shot w c v p.a J) :
    f.endpoint (0,p,0) = leading (p,pos (-p.a)) := by
  rw [Shot.endpoint,Shot.starY,Shot.zoom0 hd hk,f.f.star0,w.reduced_zero (Nat.succ_pos _)]

namespace Ratios
variable (s : Ratios F Z ρ p j r)
include s

lemma end_limit (f : Shot w c v p.a J) :
    Tendsto (fun i => f.endpoint (Z i)) F (𝓝 (leading (p,pos (-p.a)))) := by
  rw [← end_value s.drift s.force f]
  exact (Shot.endpoint_c s.drift s.force f).continuousAt.tendsto.comp s.lim

lemma rev_end_limit (g : Shot w c v (-p.a) J) :
    Tendsto (fun i => g.endpoint (revZ (Z i))) F (𝓝 (leading (p.flip,pos p.a))) := by
  have hd : p.flip.δ = 0 := by simp [s.drift]
  have hk : p.flip.k = -1 := s.force
  have he := end_value hd hk g
  conv_rhs at he => rw [Settings.flip_a,neg_neg]
  rw [← he]
  exact (Shot.endpoint_c hd hk g).continuousAt.tendsto.comp
    (((revZ_c (s := 1)).continuous.tendsto _).comp s.lim)

theorem from_bounded (h : MixedControl F Z f g) : ScaledMixed F Z ρ f g := by
  obtain ⟨e₁,e₂,h₁,⟨l,h₂⟩,he⟩ := h
  refine ⟨e₁,_,h₁,⟨_,(Lift.of_limit s.tilt).mul h₂⟩,?_⟩
  filter_upwards [he,tendsto_fst.eventually s.positive] with y hy hρ
  rw [hy]
  field_simp

theorem from_large [NeBot F] (h : Match i₀ i₁) (hm : p.m = 0) (hg : p.g = 1) :
    ScaledMixed F Z ρ i₀ i₁ := by
  obtain ⟨q,⟨l,hq⟩,he⟩ := s.divide (coeffs_c s.drift s.force i₀ i₁).2.2
    (fun ha _ hz => (h.equal ha hz).2.1)
  have hl : Tendsto (fun i => i₀.endpoint (Z i)) F (𝓝 1) := by
    simpa only [leading,hm,hg,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,_root_.sub_zero,zero_add] using s.end_limit i₀
  refine ⟨_,_,⟨_,Lift.const 0⟩,⟨_,hq.div (Lift.of_limit hl) one_ne_zero⟩,?_⟩
  filter_upwards [tendsto_fst.eventually he,tendsto_fst.eventually
    (hl.eventually (eventually_ne_nhds one_ne_zero))] with y hy hn
  rw [sampled,hy,mul_zero,zero_add];field_simp

end Ratios
end CrossZero.UpperArc.Peak
