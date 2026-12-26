module

public import CrossZero.CutFarSlope

@[expose] public section

/-! Strictly negative comparison derivative at the larger scale
in the comparable branch, with a possibly critical slow quadratic. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T T' b g β : ℝ} {ι : Type*} {F : Filter ι} {p : ι → Params}
    {h u u' L : ι → ℝ}


namespace Finite
variable {B : ℝ} (s : Finite F p h u a (-1) T)
include s

theorem far_cut [NeBot F] (hL : Tendsto L F (𝓝 0))
    (hB : ∀ᶠ i in F, 0 < L i ∧ (p i).B = (L i)^2)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 0)) (hb : Tendsto (fun i => (p i).b/L i) F (𝓝 β))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (ha : ∀ᶠ i in F, 0 < (p i).α)
    (ht : Tendsto (fun i => (p i).b/L i/((p i).α/h i)) F (𝓝 B))
    (hd : Tendsto (fun i => (p i).δ/((p i).α/h i)) F (𝓝 0)) :
    ∀ᶠ i in F, 0 < (p i).signedPhase ∧ deriv ((p i).D 1) (u i) < 0 ∧
      Peak.Prefix ((p i).D 1) (p i).signedPhase (u i) := by
  obtain ⟨_,hM,_,_,he⟩ := pair a s.regular 2 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨_,⟨f⟩,⟨g⟩⟩ := hc.exists
  let X (i : ι) := Far.coords c (L i) (h i) (p i) (u i)
  let z := Far.unpack ∘ X
  have hx : Tendsto X F (𝓝 (Far.ref a (-1) β T)) := s.large_chart c hL hm hb
  have hz : Tendsto z F (𝓝 ((0:ℝ),Far.preset a (-1) β,T)) :=
    ((Far.unpack_c (r := 1)).continuous.tendsto _).comp hx
  have hr : ∀ᶠ i in F, Far.cone (X i) := by
    filter_upwards [s.pos,hB] with i hi hi'
    exact ⟨div_pos hi'.1 f.exit.scale,div_pos hi hi'.1⟩
  have hu : ∀ᶠ i in F, 0 < (p i).α/h i := (ha.and s.pos).mono fun _ h => div_pos h.1 h.2
  have hn := Far.cut_slope hM f g hx hr
    (ge_of_tendsto s.tilt (hu.mono fun _ h => h.le)) hu ht hd
  have hh : ∀ᶠ i in F, ValidZ c (z i) := by
    filter_upwards [hB,hv,s.pos,hr] with i hi hi' hp hj
    have hp' : UpperArc.field c (z i) = p i := Far.coords_field f.exit.scale hi.1 hp hi.2 _
    have hq : heightQ c (z i) = u i := Far.coords_height f.exit.scale hi.1 hp _ _
    exact ⟨hj.1,hj.2,by rwa [hp',hq]⟩
  filter_upwards [valid_pair rfl hz f g hh,hn,hB,s.pos,ha,
    signed_on_negative s.field s.force_negative] with i hi h' hi' hp hα hδ
  have hp' : UpperArc.field c (z i) = p i := Far.coords_field f.exit.scale hi'.1 hp hi'.2 _
  have hq : heightQ c (z i) = u i := Far.coords_height f.exit.scale hi'.1 hp _ _
  obtain ⟨d,hd,he⟩ := hi.2.2.numerator_sign (z := z i) hi.1
  rw [hp',hq,Params.D_deriv_factor] at he
  have hu : deriv ((p i).D 1) (u i) < 0 :=
    neg_of_mul_neg_right (he.trans_lt (mul_neg_of_pos_of_neg hd h')) (sq_nonneg _)
  have hs := hδ hα (hi'.2.trans_gt (pow_pos hi'.1 2))
  exact ⟨hs,hu,Peak.Prefix.of_neg hs hu⟩

end Finite
end CrossZero.UpperArc
