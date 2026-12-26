module

public import CrossZero.PathEntrances

@[expose] public section

/-! Ordinary passage remains open right up to the moving saddle.
For t>0 the extension is precisely the difference of the two
first arrivals of this same field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
namespace Setup
variable (P : Setup)

lemma coord_limit : Tendsto coord (𝓝 0) (𝓝 (Peak.ref 1,0)) := by
  rw [← coord_zero];exact (coord_c (s := 1)).continuous.continuousAt

lemma passages : ∃ C D : ℝ, ∀ᶠ x in 𝓝 (0:Full), 0 < x.1.1.1 →
    P.w.OrdinaryPassage P.c P.v C P.l.ε (P.entranceL x) ∧
    P.w.OrdinaryPassage P.c P.v D P.j.ε (P.entranceR x) := by
  obtain ⟨C,_,hC⟩ := P.w.ordinary_near (by decide) (by decide) P.fits.1 P.fits.2.1 rfl
    left_ord P.l.exit P.l.norm P.l.valid P.l.level
  obtain ⟨D,_,hD⟩ := P.w.ordinary_near (by decide) (by decide) P.fits.1 P.fits.2.2 right_d
    right_ord P.j.exit P.j.norm P.j.valid P.j.level
  rw [← P.eL] at hC
  rw [← P.eR] at hD
  refine ⟨C,D,?_⟩
  filter_upwards [P.entranceL_c.continuousAt.eventually hC,
    P.entranceR_c.continuousAt.eventually hD] with x hl hr hm
  exact ⟨hl hm rfl,hr hm rfl⟩

lemma positive : ∀ᶠ x in 𝓝 (0:Full), 0 < x.1.1.1 →
    0 < P.l.tail (coord x) ∧ 0 < P.j.tail (swap (coord x)) := by
  obtain ⟨C,D,he⟩ := P.passages
  filter_upwards [he] with x hx hr
  have hl := (hx hr).1.positive
  have hj := (hx hr).2.positive
  rw [P.entryR] at hj
  exact ⟨hl,hj⟩

structure Live (P : Setup) (x : Full) : Prop where
  both : Peak.Both P.l P.j (coord x)
  domain : (P.phys x).openTurn (P.top x)
  exactF : (P.phys x).f (P.top x) = P.F x

theorem live (L : ℝ) : ∀ᶠ x in 𝓝 (0:Full), 0 < x.1.1.1 → 0 < x.1.1.2 →
    L < P.top x ∧ P.Live x := by
  filter_upwards [P.positive,coord_limit.eventually (Peak.both_near P.l P.j),
    coord_limit.eventually (Peak.open_near P.l P.j L),
    coord_limit.eventually (Peak.split P.l P.j)] with x hp hb ho he hr ht
  have hm : 0 < (coord x).1.m := by rwa [coord_m]
  have hh := (hb hm ht).1.mp ((hb hm ht).2.mpr (hp hr))
  have hd := (ho hm ht).2.1.mpr hh
  have hf := he hh
  rw [actual_eq] at hd hf
  exact ⟨(ho hm ht).1,hh,hd,hf⟩

def d (z : Arg) := (P.c*z.1.1)^2
lemma d_pos (hr : 0 < z.1.1) : 0 < P.d z := sq_pos_of_pos (mul_pos P.pos hr)

structure LogLaw (P : Setup) (z : Arg) : Prop where
  tl : 0 < P.TL z
  tr : 0 < P.TR z
  left : -P.d z*Real.log (P.TL z) = P.AL z+commonLog P.c z.1.1
  right : -P.d z*Real.log (P.TR z) = P.AR z+commonLog P.c z.1.1

theorem logs : ∀ᶠ z in 𝓝 (0:Arg), 0 < z.1.1 → P.LogLaw z := by
  obtain ⟨C,D,he⟩ := P.passages
  have hc : ContinuousAt (fun z : Arg => (z,(0:ℝ))) 0 := by fun_prop
  filter_upwards [hc.eventually he,hc.eventually P.positive] with z hz hp hr
  have hl := (hz hr).1.value
  have hj := (hz hr).2.value
  rw [show (P.entranceL (z,0)).2.1.δ = 0 from rfl,abs_zero,mul_zero,
    abs_nonpos_iff,sub_eq_zero] at hl
  rw [show (P.entranceR (z,0)).2.1.δ = 0 from neg_zero,abs_zero,mul_zero,
    abs_nonpos_iff,sub_eq_zero,Weight.costValue,P.entryR] at hj
  exact ⟨(hp hr).1,(hp hr).2,hl,hj⟩

end Setup
end CrossZero.Transition
