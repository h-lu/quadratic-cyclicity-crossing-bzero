module

public import CrossZero.AfterShape
public import CrossZero.DoubleChain

@[expose] public section

/-! Even when the normal level is chosen independently in each
patch, the two ends of a comparison refer to the same physical
field and turns. The outgoing comparisons can therefore be joined. -/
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

def Supply (w : Weight b (N+2)) (c : ℝ) :=
  ∀ {κ a e : ℝ} {g : Sector c κ}, Box g a e →
    ∃ v : ℝ, Nonempty (Leg w c v 2) ∧ Nonempty (After.Profile g b a e v) ∧
      Nonempty (Station w c v (-2) 1)

theorem supply {R : ℝ} {b : Chart (outer R) (8+1)} (w : Weight b (N+2))
    (hR : 1 ≤ R) (hl : ‖ref 2‖ < R) (hr : ‖ref (-2)‖ < R) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), Supply w c := by
  filter_upwards [w.valid (Nat.succ_pos _) hR hr,legs w hR hl (by norm_num : (-2:ℝ) < 2),
    strips b hR hr,self_mem_nhdsWithin] with c hw hf he hc κ a e g hh
  obtain ⟨out,hn,ε,hε,hv⟩ := hw
  obtain ⟨v,hl,hp,hε'⟩ := (hf.and ((profiles hh hc he).and (Ioo_mem_nhdsGT hε))).exists
  exact ⟨v,hl,hp,⟨out,hn,ε,Ioo_subset_Ioc_self hε',hv⟩⟩

variable (d)
def Q (a : ℝ) (H : ι → ℝ) (P : ι → Params) (i : ι) (l : ℝ) :=
  d.height H P i (Profile.tag g a (mirror c H P i,l))

include s₀
lemma chain (hc : 0 < c) (hw : Supply w c) (hs : σ.valid F P H)
    (ha : 0 < a) (hV : V ∈ Ioo 0 (endR a)) (hb : ∀ e ∈ Icc 0 V, Box g a e) :
    ∀ᶠ i in F, ∀ l ∈ Ioc 0 V, 0 < g.B (mirror c H P i,1+a) →
      Through σ (P i) ((H i)^N) (Q d a H P i l) (Q d a H P i V) := by
  let R (i : ι) (l r : ℝ) := 0 < g.B (mirror c H P i,1+a) →
    Through σ (P i) ((H i)^N) (Q d a H P i l) (Q d a H P i r)
  apply subdivision (R := R) (fun i l r t h₁ h₂ hp => (h₁ hp).trans (h₂ hp))
  intro e he
  obtain ⟨v,⟨f⟩,⟨h⟩,⟨hr⟩⟩ := hw (hb e he)
  obtain ⟨ε,hε,hh⟩ := (h.test d f hc hr).span s₀ hs
  refine ⟨ε,hε,?_⟩
  filter_upwards [hh,mirror_pos hc s₀] with i hi hm l r hl hr hl' hlr hr' hp
  have he (t) (ht : t ∈ Icc l r) : (h.patch d hc).live (Escape.coord c H P i t) :=
    ⟨hm,mul_pos (T_pos ha ⟨hl'.trans_le ht.1,
      (ht.2.trans hr').trans_lt (hV.2.trans (end_lt ha))⟩) hp⟩
  have hu := hi l r hl hr hlr he
  rw [d.reading _ hc,d.reading _ hc] at hu
  exact hu

end After
end CrossZero.UpperArc.Double
