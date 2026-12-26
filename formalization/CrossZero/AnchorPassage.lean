module

public import CrossZero.AnchorBracket

@[expose] public section

/-! Ordinary and obstructed limits of the true bottom actions at
a ramified turn. The same lemmas apply after reversing the field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}

structure Approach (F : Filter ι) (Z : ι → Zoom) (p : Settings) : Prop where
  mass : p.m = 1
  drift : p.δ = 0
  force : p.k = -1
  lim : Tendsto Z F (𝓝 (0,p,0))
  point : ∀ᶠ i in F, 0 < (Z i).1 ∧ (Z i).2.1.m = 1 ∧ 0 < (Z i).2.2

def costAt (f : Shot w c v a J) (z : Zoom) := w.costSlope c v (f.Y z)

namespace Approach
variable (e : Approach F Z p)
include e

lemma flip : Approach F (revZ ∘ Z) p.flip :=
  ⟨e.mass,by simp [e.drift],e.force,rev_lim e.lim,e.point⟩

lemma coord : Tendsto (zoom ∘ Z) F (𝓝 (ref p.a,0)) := by
  have ht := zoom_lim e.lim e.drift
  rw [e.force] at ht
  exact ht

lemma positive : ∀ᶠ i in F, 0 < (zoom (Z i)).1.m := by
  filter_upwards [e.point] with i hi
  exact mul_pos hi.1 (hi.2.1.trans_gt one_pos)

lemma foot (f : Shot w c v p.a J) : Tendsto (f.Y ∘ Z) F (𝓝 (0,p,pos (-p.a))) := by
  have hl := f.L_c.continuousAt.tendsto.comp e.coord
  rw [f.L₀] at hl
  exact e.lim.fst_nhds.prodMk_nhds (e.lim.snd_nhds.fst_nhds.prodMk_nhds hl)

lemma ordinary (f : Shot w c v p.a J) (hM : Fits B₀ p.a (-1)) (ho : Ordinary p (pos (-p.a))) :
    (∀ᶠ i in F, f.openAt (zoom (Z i))) ∧
      Tendsto (costAt f ∘ Z) F (𝓝 (ordinaryValue (p,pos (-p.a)))) := by
  have he : Exit b c (atLimit p.a p.k) := by rw [e.force];exact f.exit
  have hn : 0 < w.normValue c (atLimit p.a p.k) := by rw [e.force];exact f.norm
  have hv : ∀ᶠ q in 𝓝 (atLimit p.a p.k), 0 < q.m → w.Valid c q f.ε := by
    rw [e.force];exact f.valid
  obtain ⟨C,_,hh⟩ := w.ordinary_near (Nat.succ_pos _) (Nat.succ_pos _)
    hM.1 (by rw [e.force];exact hM.2.1) e.drift ho he hn hv f.level
  have ht := e.foot f
  have ha : ∀ᶠ i in F, w.OrdinaryPassage c v C f.ε (f.Y (Z i)) :=
    ((ht.eventually hh).and e.point).mono fun _ hi => hi.1 hi.2.1 hi.2.2.1
  have hs := w.finite_smooth (Nat.succ_pos _) (Nat.succ_pos _) e.mass e.drift ho he hn
    (V := fixedV v) f.level.1 contDiffAt_const
  exact ⟨ha.mono fun _ hi => hi.domain,(Weight.ordinary_limits e.drift ht hs.1 hs.2 ha).2⟩

lemma obstructed (f : Shot w c v p.a J) (hs : b.Slow c)
    (ho : ∀ᶠ i in F, f.openAt (zoom (Z i))) (hb : pos (-p.a) ≤ p.b) (hg : p.g = 0) :
    Tendsto (costAt f ∘ Z) F atTop := by
  have he : Exit b c (atLimit p.a p.k) := by rw [e.force];exact f.exit
  have hn : 0 < w.normValue c (atLimit p.a p.k) := by rw [e.force];exact f.norm
  have hv : ∀ᶠ q in 𝓝 (atLimit p.a p.k), 0 < q.m → w.Valid c q f.ε := by
    rw [e.force];exact f.valid
  have hh := w.near (Nat.succ_pos _) (Nat.succ_pos _) e.drift (pos_pos (-p.a)).le he hs hn hv f.level.1
  have ht := e.foot f
  have hy : ∀ᶠ i in F, b.OpenPath c (f.Y (Z i)) := by
    filter_upwards [ho,e.point,e.coord.eventually (f.L_c.continuousAt.eventually
      (lt_mem_nhds f.Lp))] with i hi hj hu
    exact ⟨hj.1,hj.2.1.trans_gt one_pos,hu,by rw [largeEntry_eq];exact hi⟩
  have hk : quadratic p p.b = 0 := by simp [quadratic,hg,sq]
  exact (hh.diverges ((pos_pos _).trans_le hb) (by rw [e.mass,one_mul];exact hb)
    (e.mass.trans_ge zero_le_one) hk ht.fst_nhds ht.snd_nhds.fst_nhds ht.snd_nhds.snd_nhds hy).2

end Approach
end CrossZero.Cusp.Anchor
