module

public import CrossZero.CornerPrefix
public import CrossZero.OrdinaryCoordinates
public import CrossZero.CornerDrift

@[expose] public section

/-! Reduce the remaining uniform theorem to the scalar test on
centred charts with finite limiting lower coefficients. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (adjustTime)
namespace Pair
variable (h : Pair W c v)
variable {ε l r β γ : ℝ} {ι : Type*} {F : Filter ι}
  {P : ι → Params} {Z : ι → Zoom} {H U X L : ι → ℝ}
variable {G₀ A₀ : ℝ} {Y : ι → Data}

def seed (G A : ℝ) : Data := (Center.origin 1 0 0 G A,0)

def Controlled (F : Filter ι) (c G A : ℝ) (Y : ι → Data) : Prop :=
  Tendsto Y F (𝓝 (seed G A)) ∧
  ∀ᶠ i in F, 0 < rad (Y i).1 ∧ SmallDrift (UpperArc.field c (chartZ c (Y i)))

def Bounded : Prop :=
  ∀ {ι : Type} {F : Filter ι} [NeBot F] {G A : ℝ} {Y : ι → Data},
    Controlled F c G A Y → h.Testing F (chartZ c ∘ Y)

lemma decode (s : Escape F P H X 1 0)
    (hb : Tendsto (fun i => (P i).b/H i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(H i)^2) F (𝓝 γ))
    (hd : ∀ᶠ i in F, SmallDrift (P i)) (hc : 0 < c) :
    ∃ Y : ι → Data, Controlled F c γ (β+1) Y ∧ Peak.Represents F P H c (chartZ c ∘ Y) := by
  let Z := Peak.family c H H P
  let Y := decodeZ c ∘ Z
  have ht : Tendsto Z F (𝓝 ((0:ℝ),bounded 1 0 β γ,0)) :=
    s.scale_limit c s.small (tendsto_const_nhds.congr'
      (s.pos.mono fun _ hi => (div_self hi.ne').symm)) hb hg
  have hx := (decode_limit c 1 0 0 β γ).comp ht
  rw [_root_.sub_zero] at hx
  have hz : Peak.Represents F P H c Z := Peak.represents hc s.pos
  have he : ∀ᶠ i in F, chartZ c (Y i) = Z i :=
    s.pos.mono fun i hi => chartZ_decode c (z := Z i) (div_self hi.ne')
  refine ⟨Y,⟨hx,?_⟩,?_⟩
  · filter_upwards [hd,hz.laws hc s.pos,he] with i hi hj hh
    rw [hh,hj.2.2.1]
    exact ⟨hj.1,hi⟩
  filter_upwards [hz,he] with i hi hh
  simpa only [Function.comp_apply,hh] using hi

end Pair

theorem direction (hh : ∀ {K : Set BasePoint} {b : Chart K (8+1)} {W : Weight b (0+1)}
    {c v : ℝ}, ∀ g : Pair W c v, g.Bounded) : Direction := by
  intro ι V P x u s he
  have hB : Tendsto (fun i => (P i).B) V (𝓝 0) := s.field.fst_nhds
  have hb : Tendsto (fun i => (P i).b) V (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hd := he.mono fun _ hi => hi.1
  have ho := he.mono fun _ hi => hi.2.1
  have hx := he.mono fun _ hi => hi.2.2
  obtain ⟨L,m,β,γ,q⟩ := Scale.select (U := V) s.small hb hB s.pos
  rcases q.nonneg.eq_or_lt with hm|hm
  · obtain ⟨r,hpass,hr⟩ := ((s.corner_cuts ho).and self_mem_nhdsWithin).exists
    have hf := s.finite_cut (t := r) ⟨one_div_pos.mpr hr,by simp [base]⟩
    have hg := hf.dominant_pos q hm.symm hpass
    obtain ⟨h₁,h₂,h₃,h₄⟩ := q.refine_second hm.symm hg
    exact s.corner_outer ⟨h₁,h₂,h₃,h₄⟩ ho hx
  obtain ⟨h₁,h₂⟩ := q.positive hm
  obtain ⟨M,_,b,W,hw⟩ := sectors 0
  obtain ⟨c,_,hc⟩ := hw.exists
  obtain ⟨v,⟨g⟩⟩ := hc.exists
  obtain ⟨Y,hy,hz⟩ := Pair.decode s h₁ h₂ hd g.scale
  exact g.call s hz h₁ h₂ hd ho hx (hh g hy)

end CrossZero.UpperArc.Corner
