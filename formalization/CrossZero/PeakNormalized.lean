module

public import CrossZero.PeakScale

@[expose] public section

/-! Recover both the centred coordinates and their signed physical
scales on the bounded chart. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {β γ B m : ℝ}

lemma MixedControl.congr {Z' : ι → Zoom} (h : MixedControl F Z f g) (he : Z =ᶠ[F] Z') :
    MixedControl F Z' f g := by
  obtain ⟨e,k,hu,hv,hm⟩ := h
  refine ⟨e,k,hu,hv,?_⟩
  filter_upwards [hm,tendsto_fst.eventually he] with y hy hh
  simp only [sampled] at hy ⊢
  rw [← hh];exact hy

def tiltOf (P : ι → Params) (h : ι → ℝ) (i : ι) := (P i).α/h i

namespace Limit
variable (s : Limit F P h u a)
include s

lemma tilt_positive (ha : ∀ᶠ i in F, 0 < (P i).α) : ∀ᶠ i in F, 0 < tiltOf P h i :=
  (ha.and s.pos).mono fun _ hi => div_pos hi.1 hi.2

lemma norm_ratios (c : ℝ) (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ))
    (ha : ∀ᶠ i in F, 0 < (P i).α)
    (hβ : Tendsto (fun i => (P i).b/L i/tiltOf P h i) F (𝓝 B))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect) :
    Ratios F (family c L h P) (tiltOf P h) ((m,a),(-1,β),(γ,0)) 1 a := by
  have hp := s.tilt_positive ha
  have ht : Tendsto (fun i => (P i).α/h i/tiltOf P h i) F (𝓝 1) :=
    tendsto_const_nhds.congr' (hp.mono fun _ hi => (div_self hi.ne').symm)
  exact ⟨s.scale_limit c hL hm hb hg,rfl,rfl,(one_mul _).symm,hp,s.tilt,ht,⟨B,hβ⟩,
    s.drift_ratio hL hl hp ht hβ hd⟩

lemma bounded_chart (c : ℝ) (hb : Tendsto (fun i => (P i).b/h i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ)) :
    Tendsto (family c h h P) F (𝓝 ((0:ℝ),bounded a (-1) β γ,0)) :=
  s.scale_limit c s.small (tendsto_const_nhds.congr'
    (s.pos.mono fun _ hi => (div_self hi.ne').symm)) hb hg

open Center

lemma centered (hc : 0 < c) (hb : Tendsto (fun i => (P i).b/h i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (ha : ∀ᶠ i in F, 0 < (P i).α)
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∃ X : ι → Data, Balanced F X a (γ- -1) (β+a) ∧
      chartZ c ∘ X =ᶠ[F] family c h h P ∧
      ∀ᶠ i in F, ∃ r > 0, (P i).signedPhase = r*(X i).1.1.2 := by
  let Y := family c h h P
  let X := decodeZ c ∘ Y
  have ht := (decode_limit c a (-1) 0 β γ).comp (s.bounded_chart c hb hg)
  have he : chartZ c ∘ X =ᶠ[F] Y := by
    filter_upwards [s.pos] with i hi
    exact chartZ_decode c (z := Y i) (div_self hi.ne')
  have hl : ∀ᶠ i in F, 0 < rad (X i).1 ∧ UpperArc.field c (chartZ c (X i)) = P i := by
    filter_upwards [he,(represents (P := P) (h := h) hc s.pos).laws hc s.pos] with i hi hh
    refine ⟨hh.1,?_⟩
    rw [← hh.2.2.1]
    exact congrArg (UpperArc.field c) hi
  refine ⟨X,balanced hc ht (hl.mono fun _ hi => hi.1) ?_,he,?_⟩
  · filter_upwards [hl,hd] with i hi hh
    rw [hi.2]
    exact hh
  have ht' : Tendsto (fun i => (X i).1.1.1.1) F (𝓝 (basePt (-1) 0)) :=
    ht.fst_nhds.fst_nhds.fst_nhds.fst_nhds
  filter_upwards [ht'.eventually (ok c (-1) 0),ha,hl,s.pos] with i hi ha' hh hp
  have hs : 0 < scale c (X i) := mul_pos hc hh.1
  have hx : 0 < (X i).1.1.1.2 := div_pos ha' hp
  refine ⟨_,mul_pos (pow_pos hs 3) hx,?_⟩
  exact (congrArg Params.signedPhase hh.2.symm).trans
    ((chartZ_signed (x := X i) hi).trans (mul_assoc _ _ _).symm)

end Limit
end CrossZero.UpperArc.Peak
