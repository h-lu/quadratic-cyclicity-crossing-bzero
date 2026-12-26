module

public import CrossZero.AfterChain

@[expose] public section

/-! Every positive incoming label below the joining value is
covered, uniformly as that value approaches zero. -/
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

variable {σ : Mode}
namespace After

lemma select (ha : 0 < a) (hV : V ∈ Ioo 0 (endR a)) (hT : T a V = U)
    (hy : 0 < t) (ht : t ≤ Sector.Landing.tag g U (p,-a)) :
    0 < g.B (p,1+a) ∧ (∃ l ∈ Ioc 0 V, Profile.tag g a (p,l) = t) := by
  let S (l : ℝ) := Profile.tag g a (p,l)
  have he : S V = Sector.Landing.tag g U (p,-a) := by
    simp only [S,Profile.tag,Sector.Landing.tag,sub_neg_eq_add,hT]
  have hs : S 0 = 0 := by simp [S,Profile.tag]
  have hu := hy.trans_le ht
  rw [← he] at hu
  have hv : V < 1 := hV.2.trans (end_lt ha)
  have hp := pos_of_mul_pos_right hu (T_pos ha ⟨hV.1,hv⟩).le
  have hc : ContinuousOn S (Icc 0 V) := fun x hx =>
    ((T_d a (hx.2.trans_lt hv)).continuousAt.mul continuousAt_const).continuousWithinAt
  obtain ⟨l,hl,hl'⟩ := intermediate_value_Icc hV.1.le hc
    (show t ∈ Icc _ _ by rw [hs,he];exact ⟨hy.le,ht⟩)
  exact ⟨hp,l,⟨hl.1.lt_of_ne (by intro h;rw [← h,hs] at hl';exact hy.ne hl'),hl.2⟩,hl'⟩

variable (d)
include s₀
lemma cover (hc : 0 < c) (hw : Supply w c) (hs : σ.valid F P H)
    (ha : a ∈ Ioc 0 U) (hU : g.Extent (2*U)) :
    ∀ᶠ i in F, ∀ t > 0, t ≤ Sector.Landing.tag g U (mirror c H P i,-a) →
      Through σ (P i) ((H i)^N) (d.height H P i t)
        (d.height H P i (Sector.Landing.tag g U (mirror c H P i,-a))) := by
  have hp := ha.1.trans_le ha.2
  obtain ⟨V,hV,hT⟩ := boundary ha.1 (show U ∈ Ioo 0 1 from ⟨hp,by linarith [hU.upper]⟩)
  have hb (e) (he : e ∈ Icc 0 V) : Box g a e := by
    have hi := hV.2.trans (end_lt ha.1)
    have hm := (increasing ha.1).monotoneOn (he.2.trans_lt hi) hi he.2
    exact ⟨ha.1,he.1,he.2.trans_lt hV.2,2*U,hU,by linarith [ha.2],by linarith⟩
  filter_upwards [chain d s₀ hc hw hs ha.1 hV hb] with i hi t ht hu
  obtain ⟨hp,l,hl,he⟩ := select ha.1 hV hT ht hu
  have hh := hi l hl hp
  have hv : Profile.tag g a (mirror c H P i,V) = Sector.Landing.tag g U (mirror c H P i,-a) := by
    simp only [Profile.tag,Sector.Landing.tag,sub_neg_eq_add,hT]
  rw [Q,Q,he,hv] at hh
  exact hh

end After
end CrossZero.UpperArc.Double
