module

public import CrossZero.FiniteContact

@[expose] public section

/-! Stop classification for families of actual high turns. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Finite
open Horizontal
variable {a k T b g β : ℝ} {ι : Type*} {F : Filter ι} [NeBot F] {p : ι → Params}
    {h u L : ι → ℝ} (s : Finite F p h u a k T)
include s

theorem bounded_type (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i) ∧ (p i).D 1 (u i) = 0) :
    BothOrd (bounded a k b g) T ∨ Touch (bounded a k b g) T := by
  obtain ⟨M,hM,B,w,he⟩ := pair_slow a s.regular 0 0
  obtain ⟨c,hs,hc⟩ := he.exists
  obtain ⟨v,⟨f⟩,⟨r⟩⟩ := hc.exists
  have ht := s.full_chart c hb hg
  apply bounded_zero_type hs hM ht f r _ (Eventually.of_forall fun _ => rfl) rfl rfl
  · filter_upwards [hv,s.pos] with i hi hp
    rw [testD,fullZoom_field f.exit.scale hp,fullZoom_height f.exit.scale hp,Params.D_factor,
      hi.2,mul_zero]
  filter_upwards [hv,s.pos] with i hi hp
  refine ⟨div_pos hp f.exit.scale,one_pos,?_⟩
  rw [fullZoom_field f.exit.scale hp,fullZoom_height f.exit.scale hp]
  exact hi.1

theorem large_strict (hL : Tendsto L F (𝓝 0)) (hB : ∀ᶠ i in F, 0 < L i ∧ (p i).B = (L i)^2)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 0)) (hb : Tendsto (fun i => (p i).b/L i) F (𝓝 β))
    (hv : ∀ᶠ i in F, (p i).passes (u i) ∧ (p i).D 1 (u i) = 0) :
    |β| < 2 := by
  obtain ⟨M,_,B,w,he⟩ := pair_slow a s.regular 0 0
  obtain ⟨c,hs,hc⟩ := he.exists
  obtain ⟨v,⟨f⟩,⟨g⟩⟩ := hc.exists
  let z (i : ι) := Far.unpack (Far.coords c (L i) (h i) (p i) (u i))
  have ht : Tendsto z F (𝓝 ((0:ℝ),Far.preset a k β,T)) :=
    ((Far.unpack_c (r := 1)).continuous.tendsto _).comp (s.large_chart c hL hm hb)
  have hh : ∀ᶠ i in F, ValidZ c (z i) ∧ testD c (z i) = 0 := by
    filter_upwards [hB,hv,s.pos] with i h h₁ hp
    have hp' : UpperArc.field c (z i) = p i := Far.coords_field f.exit.scale h.1 hp h.2 _
    have hq : heightQ c (z i) = u i := Far.coords_height f.exit.scale h.1 hp _ _
    rw [ValidZ,testD,hp',hq,Params.D_factor,h₁.2,mul_zero]
    exact ⟨⟨div_pos h.1 f.exit.scale,div_pos hp h.1,h₁.1⟩,rfl⟩
  exact large_zero_type hs ht f g (hh.mono fun _ h => h.1) (Eventually.of_forall fun _ => rfl)
    rfl rfl rfl (hh.mono fun _ h => h.2)

theorem large_directed (hL : Tendsto L F (𝓝 0)) (hB : ∀ᶠ i in F, 0 < L i ∧ (p i).B = (L i)^2)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 0)) (hb : Tendsto (fun i => (p i).b/L i) F (𝓝 β))
    (hv : ∀ᶠ i in F, (p i).passes (u i) ∧ (p i).D 1 (u i) = 0)
    (hd : ∀ᶠ i in F, 0 < (p i).phaseDefect ∧ |(p i).δ| ≤ (p i).phaseDefect) :
    ∀ᶠ i in F, Bstar (p i).k < (p i).B ∧ (p i).directed (u i) := by
  filter_upwards [s.large hL hB hm hb (s.large_strict hL hB hm hb hv),hv,hd] with i hi hh hp
  exact ⟨hi.1,hi.2.2 hp.1 hp.2 hh.2⟩

end CrossZero.UpperArc.Finite
