module

public import CrossZero.PeakAxis
public import CrossZero.DriftArithmetic

@[expose] public section

/-! The comparison of the two arrivals has an extended remainder
flat in the same scale with the two exact centre identities. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {x : Family}

open Center

def difference (f : Shot w c v a J) (g : Shot w c v (-a) J) (x : Family) :=
  f.tail x-g.tail (swap x)

lemma power (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∃ R : Family → ℝ, ContDiffAt ℝ 7 R (ref a,0) ∧
      ∀ x : Family, difference f g x = x.1.m^(N+1)*R x := by
  obtain ⟨F,hF,hf⟩ := f.small (by decide)
  obtain ⟨G,hG,hg⟩ := g.small (by decide)
  rw [show (ref (-a),(0:ℝ)) = swap (ref a,0) from (swap_limit _ _ _).symm] at hG
  refine ⟨fun x => F x-G (swap x),hF.sub (hG.comp _ (f := swap) swap_c.contDiffAt),fun x => ?_⟩
  rw [difference,hf,hg,mul_sub];rfl

lemma shift_c (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ContDiffAt ℝ (8+1:ℕ) (shift b c) (ref a,0) ∧ 0 < shift b c (ref a,0) := by
  have hi := g.exit.factor_c (Nat.succ_pos _)
  rw [← flip_ref] at hi
  constructor
  · exact ((f.exit.factor_c (Nat.succ_pos _)).comp (ref a,0) (f := Prod.fst)
      contDiffAt_fst).add (hi.comp (ref a,0) (f := fun x : Family => x.1.flip)
        (Settings.flip_c.contDiffAt.comp _ (f := Prod.fst) contDiffAt_fst))
  · change 0 < b.floorFactor c (ref a) + b.floorFactor c (ref a).flip
    rw [flip_ref]
    exact add_pos (f.exit.factor_pos (Nat.succ_pos _)) (g.exit.factor_pos (Nat.succ_pos _))

lemma split (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), Both f g x →
      (x.1.actual c).f (f.top x) = x.1.δ * shift b c x + difference f g x := by
  filter_upwards [continuousAt_fst.eventually f.exit.floor_split,
    (swap_t a).eventually (continuousAt_fst.eventually g.exit.floor_split)] with x hx hy h
  change b.floor c x.1.flip = x.1.flip.δ*b.floorFactor c x.1.flip at hy
  rw [h.value,hx,hy,Settings.flip_δ,shift,difference]
  ring

lemma vanish_axis (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (basePt (-1) 0,a), inward x → difference f g (axis c x) = 0 := by
  have ht := (axis_c c a (-1) 0).tendsto
  rw [axis0] at ht
  filter_upwards [axis_both f g,axis_exact f g,ht.eventually (split f g)] with x hb he hs hm
  have hv := (hs (hb hm)).symm.trans (he hm).1
  rwa [show (axis c x).1.δ = 0 from rfl,zero_mul,zero_add] at hv

lemma vanish_symmetric (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 → swap x = x → difference f g x = 0 := by
  filter_upwards [f.good,(swap_t a).eventually g.good,
    continuousAt_fst.eventually (f.e.reflect g.e)] with x hx hy he hm ht hs
  have h₁ := hx hm ht
  have h₂ : g.Good x := hs ▸ hy hm ht
  have hq : g.physical x = f.physical x := by
    have hflip : x.1.flip = x.1 := congrArg Prod.fst hs
    rw [hflip] at he
    simp only [Shot.physical,Cap.height,turnY,he]
  rw [difference,hs]
  by_cases hr : reaches c (f.physical x)
  · have hv := h₂.value (hq.symm ▸ hr)
    rw [Shot.top,hq] at hv
    exact sub_eq_zero.mpr (add_left_cancel ((h₁.value hr).symm.trans hv))
  · rw [h₁.zero hr,h₂.zero (hq.symm ▸ hr),_root_.sub_zero]

end CrossZero.UpperArc.Peak
