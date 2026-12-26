module

public import CrossZero.PeakSpan
public import CrossZero.PeakPhysical
public import CrossZero.CutBounded
public import CrossZero.CutFar

@[expose] public section

/-! A common cut for a converging family of fields and the true
time parameter of its high endpoint. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}


def CutRule (F : Filter ι) (P : ι → Params) (h : ι → ℝ) (a : ℝ) :=
  ∀ (v v' : ι → ℝ) (T T' : ℝ), Finite F P h v a (-1) T → Finite F P h v' a (-1) T' →
    T < T' → (∀ᶠ i in F, (P i).passes (v i)) → (∀ᶠ i in F, (P i).passes (v' i)) →
      ∀ᶠ i in F, Prefix ((P i).D 1) (P i).signedPhase (v i)

def Represents (F : Filter ι) (P : ι → Params) (h : ι → ℝ) (c : ℝ) (Z : ι → Zoom) :=
  ∀ᶠ i in F, 0 < (Z i).1 ∧ (zoom (Z i)).1 = (physical c (h i) (P i) 0).1

def cut (f : Shot w c v a J) (Z : ι → Zoom) (t : ℝ) (i : ι) := atQ f (Z i) t
def clock (f : Shot w c v a J) (h : ι → ℝ) (P : ι → Params) (u : ι → ℝ) (i : ι) :=
  (Limit.chartCoord f (h i) (P i) (u i)).2

lemma Represents.laws (hz : Represents F P h c Z) (hc : 0 < c) (hh : ∀ᶠ i in F, 0 < h i) :
    ∀ᶠ i in F, 0 < (Z i).1 ∧ 0 < (zoom (Z i)).1.m ∧ field c (Z i) = P i ∧
      c*(zoom (Z i)).1.m = h i := by
  filter_upwards [hz,hh] with i hi hp
  rw [← actual_zoom,hi.2,physical_field hc hp]
  exact ⟨hi.1,div_pos hp hc,rfl,mul_div_cancel₀ _ hc.ne'⟩

namespace Limit
variable (s : Limit F P h u a)
include s

lemma finite_cut (f : Shot w c v a J) (hz : Represents F P h c Z) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Finite F P h (cut f Z t) a (-1) (1-t^J) := by
  have h₁ := pow_lt_one₀ ht.1.le ht.2 f.power.ne'
  have h₂ := pow_pos ht.1 J
  refine ⟨s.field,s.small,s.pos,s.tilt,s.force,?_,sub_pos.mpr h₁,by unfold base;linarith⟩
  have het := f.e.smooth.continuousAt.tendsto.comp (s.chart c).fst_nhds
  rw [f.e.atRef] at het
  refine (het.sub_const (t^J)).congr' ?_
  filter_upwards [hz,s.pos,hz.laws f.exit.scale s.pos] with i hi hp hh
  change f.e.E (physical c (h i) (P i) (u i)).1-t^J =
    (h i)^2*((f.e.E (zoom (Z i)).1-t^J)/(c*(zoom (Z i)).1.m)^2)
  rw [hh.2.2.2,hi.2,mul_div_cancel₀ _ (pow_pos hp 2).ne']
  rfl

lemma clock_limit (f : Shot w c v a J) : Tendsto (clock f h P u) F (𝓝 0) :=
  (s.coord_limit f).snd_nhds

lemma endpoint (f : Shot w c v a J) (hz : Represents F P h c Z)
    (hr : ∀ᶠ i in F, (P i).regular (u i)) :
    ∀ᶠ i in F, 0 < clock f h P u i ∧ atQ f (Z i) (clock f h P u i) = u i := by
  filter_upwards [hz,s.coord_correct f,hr] with i hi hh hm
  obtain ⟨_,ht,_,he⟩ := hh hm
  refine ⟨ht,?_⟩
  change f.top ((zoom (Z i)).1,clock f h P u i) = u i
  rw [hi.2]
  exact he

lemma cut_below (f : Shot w c v a J) (hz : Represents F P h c Z)
    {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hx : Tendsto (fun i => (h i)^2*x i) F (𝓝 1)) :
    ∀ᶠ i in F, cut f Z t i < x i := by
  have hb := (s.finite_cut f hz ht).height
  filter_upwards [hb.eventually_lt hx (sub_lt_self _ (pow_pos ht.1 _)),s.pos] with i hi hp
  exact lt_of_mul_lt_mul_left hi (sq_nonneg _)

end Limit
end CrossZero.UpperArc.Peak
