module

public import CrossZero.CenterAxis

@[expose] public section

/-! Exact vanishing of the extended tail difference along both
centre axes, including the symmetric obstruction case. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Center
open Horizontal Defect
variable {n N : ℕ} {v c a k T M : ℝ}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}

def difference (f : Side w c v a k T) (g : Side w c v (-a) k T) (x : Family) :=
  f.tail x-g.tail (swap x)

lemma power (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∃ R : Family → ℝ, ContDiffAt ℝ (n+1:ℕ) R (atLimit a k,T) ∧
      ∀ x : Family, difference f g x = x.1.m^(N+1)*R x := by
  obtain ⟨F,hF,hf⟩ := f.small
  obtain ⟨G,hG,hg⟩ := g.small
  rw [← swap_limit] at hG
  refine ⟨fun x => F x-G (swap x),hF.sub (hG.comp _ (f := swap) swap_c.contDiffAt),fun x => ?_⟩
  rw [difference,hf,hg,mul_sub];rfl

def shift (b : Chart (outer M) (n+1)) (c : ℝ) (x : Family) :=
  b.floorFactor c x.1 + b.floorFactor c x.1.flip

lemma shift_c (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ContDiffAt ℝ (n+1:ℕ) (shift b c) (atLimit a k,T) ∧ 0 < shift b c (atLimit a k,T) := by
  have he : (atLimit a k).flip = atLimit (-a) k := congrArg Prod.fst (swap_limit a k T)
  have hi := g.exit.factor_c (Nat.succ_pos _)
  rw [← he] at hi
  constructor
  · exact ((f.exit.factor_c (Nat.succ_pos _)).comp (atLimit a k,T) (f := Prod.fst)
      contDiffAt_fst).add (hi.comp (atLimit a k,T) (f := fun x : Family => x.1.flip)
        (Settings.flip_c.contDiffAt.comp _ (f := Prod.fst) contDiffAt_fst))
  · change 0 < b.floorFactor c (atLimit a k) + b.floorFactor c (atLimit a k).flip
    rw [he]
    exact add_pos (f.exit.factor_pos (Nat.succ_pos _)) (g.exit.factor_pos (Nat.succ_pos _))

lemma split (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), Both f g x →
      (x.1.actual c).f (Q c x) = x.1.δ * shift b c x + difference f g x := by
  have ht := (swap_c (r := 1)).continuous.tendsto (atLimit a k,T)
  rw [swap_limit] at ht
  filter_upwards [continuousAt_fst.eventually f.exit.floor_split,
    ht.eventually (continuousAt_fst.eventually g.exit.floor_split)] with x hx hy h
  change b.floor c x.1.flip = x.1.flip.δ*b.floorFactor c x.1.flip at hy
  rw [h.value,hx,hy,Settings.flip_δ,shift,difference]
  ring

lemma vanish_axis (hM : Fits M a k) (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (basePt k T,a), x.1 ∈ cone → difference f g (axis c x) = 0 := by
  have ht := (axis_c c a k T).tendsto
  rw [axis0] at ht
  filter_upwards [axis_both hM f g,axis_exact hM f g,ht.eventually (split f g)] with x hb he hs hm
  have hv := (hs (hb hm)).symm.trans (he hm).1
  rwa [show (axis c x).1.δ = 0 from rfl,zero_mul,zero_add] at hv

lemma vanish_symmetric (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m → swap x = x → difference f g x = 0 := by
  have ht := (swap_c (r := 1)).continuous.tendsto (atLimit a k,T)
  rw [swap_limit] at ht
  filter_upwards [f.good,ht.eventually g.good] with x hx hy hm he
  have h₁ := hx hm
  have h₂ : g.Good x := he ▸ hy hm
  rw [difference,he]
  by_cases hr : reaches c x
  · exact sub_eq_zero.mpr (add_left_cancel ((h₁.value hr).symm.trans (h₂.value hr)))
  · rw [h₁.zero hr,h₂.zero hr,_root_.sub_zero]

end CrossZero.UpperArc.Center
