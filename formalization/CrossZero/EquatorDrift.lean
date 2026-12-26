module

public import CrossZero.EquatorAxis
public import CrossZero.PeakDrift

@[expose] public section

/-! At any true closure the drift is flat relative to the phase
defect, uniformly as the turn moves to the equator. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {N : ℕ}
    {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
open Center

@[simp] lemma flip_ref (a : ℝ) : (ref a).flip = ref (-a) :=
  congrArg Prod.fst (tip_swap a)

def difference (f : Leg w c v a) (g : Leg w c v (-a)) (x : Family) :=
  f.tail x-g.tail (swap x)

lemma power (f : Leg w c v a) (g : Leg w c v (-a)) :
    ∃ R : Family → ℝ, ContDiffAt ℝ 9 R (ref a,0) ∧
      ∀ x : Family, difference f g x = x.1.m^(N+1)*R x := by
  obtain ⟨F,hF,hf⟩ := f.small
  obtain ⟨G,hG,hg⟩ := g.small
  rw [← tip_swap] at hG
  refine ⟨fun x => F x-G (swap x),hF.sub (hG.comp _ (f := swap) swap_c.contDiffAt),fun x => ?_⟩
  rw [difference,hf,hg,mul_sub];rfl

lemma shift_c (f : Leg w c v a) (g : Leg w c v (-a)) :
    ContDiffAt ℝ (8+1:ℕ) (shift b c) (ref a,0) ∧ 0 < shift b c (ref a,0) := by
  have hi := g.station.exit.factor_c (Nat.succ_pos _)
  rw [show atLimit (-a) 1 = (ref a).flip from (flip_ref a).symm] at hi
  constructor
  · exact ((f.station.exit.factor_c (Nat.succ_pos _)).comp (ref a,0) (f := Prod.fst)
      contDiffAt_fst).add (hi.comp (ref a,0) (f := fun x : Family => x.1.flip)
        (Settings.flip_c.contDiffAt.comp _ (f := Prod.fst) contDiffAt_fst))
  · change 0 < b.floorFactor c (ref a) + b.floorFactor c (ref a).flip
    rw [flip_ref]
    exact add_pos (f.station.exit.factor_pos (Nat.succ_pos _)) (g.station.exit.factor_pos (Nat.succ_pos _))


lemma split (f : Leg w c v a) (g : Leg w c v (-a)) :
    ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 → (x.1.actual c).passes (top c x) →
      (x.1.actual c).f (top c x) = x.1.δ * shift b c x + difference f g x := by
  filter_upwards [continuousAt_fst.eventually f.station.exit.floor_split,
    (swap_t a).eventually (continuousAt_fst.eventually g.station.exit.floor_split),
    near f g] with x hx hy hn hm hs ho
  change b.floor c x.1.flip = x.1.flip.δ*b.floorFactor c x.1.flip at hy
  have hv := (hn hm hs).gates.value ho
  rw [hv,passDelta,hx,hy,Settings.flip_δ,shift,difference]
  unfold Leg.tail Leg.entry swap
  ring

lemma vanish_axis (ha : |a| < 2) (f : Leg w c v a) (g : Leg w c v (-a)) :
    ∀ᶠ x in 𝓝 (basePt 1 0,a), Peak.inward x → difference f g (Center.axis c x) = 0 := by
  have ht := (Center.axis_c c a 1 0).tendsto
  rw [axis0] at ht
  filter_upwards [axis_pass f g ha,axis_exact f g ha,ht.eventually (split f g)] with x hb he hs hm
  have hv := (hs hm.1 hm.2 (hb hm)).symm.trans (he hm).1
  rwa [show (Center.axis c x).1.δ = 0 from rfl,zero_mul,zero_add] at hv

lemma vanish_symmetric (f : Leg w c v a) (g : Leg w c v (-a)) :
    ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 → swap x = x → difference f g x = 0 := by
  filter_upwards [f.gate,(swap_t a).eventually g.gate] with x hx hy hm ht hs
  have h₁ := hx hm ht
  have h₂ : Gate w c v x.1 (top c x) (g.L x) := hs ▸ hy hm ht
  rw [difference,hs]
  by_cases hr : HitAt x.1 c (top c x)
  · exact sub_eq_zero.mpr (add_left_cancel ((h₁.value hr).symm.trans (h₂.value hr)))
  · have h₁' := h₁.active.choose_spec.1.vanishes h₁.range (mt h₁.domain.mpr hr) (fixedV v)
    have h₂' := h₂.active.choose_spec.1.vanishes h₂.range (mt h₂.domain.mpr hr) (fixedV v)
    exact sub_eq_zero.mpr (h₁'.trans h₂'.symm)

variable {w : Weight b (N+2)}

lemma relative (ha : |a| < 2) (f : Leg w c v a) (g : Leg w c v (-a)) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 → (x.1.actual c).passes (top c x) →
      (x.1.actual c).f (top c x) = 0 →
      |x.1.δ| ≤ (c*x.1.m)^N * (x.1.actual c).phaseDefect := by
  obtain ⟨R,hR,he⟩ := power f g
  have hg : ∀ᶠ x in 𝓝 (basePt 1 0,a), x.1 ∈ Peak.conePos → R (Center.axis c x) = 0 := by
    filter_upwards [vanish_axis ha f g] with x hx hm
    have hh := hx hm
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (show 0 < (Center.axis c x).1.m from hm.1).ne')
  have hs : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), baseOf x ∈ Peak.conePos → swap x = x → R x = 0 := by
    filter_upwards [vanish_symmetric f g] with x hx hm h
    have hh := hx hm.1 hm.2 h
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (show 0 < x.1.m from hm.1).ne')
  obtain ⟨U,V,W,hU,hV,hW,hf⟩ := factors_on (hR.of_le (by norm_num)) hg hs
  obtain ⟨hc,hp⟩ := shift_c f g
  let L (x : Family) := shift b c x+x.1.m^(N+2)*W x
  have hl : ContinuousAt L (ref a,0) :=
    hc.continuousAt.add ((continuousAt_fst.fst.fst.pow _).mul hW)
  have hl' : 0 < L (ref a,0) := by simpa only [L,ref,m_limit,zero_pow (by omega : N+2 ≠ 0),
    zero_mul,add_zero] using hp
  filter_upwards [drift_near f.station.exit.scale N hl hU hV hl',hf,split f g]
    with x hd h₁ h₂ hm ht ho hz
  apply hd hm
  rw [h₂ hm ht ho,he,h₁ ⟨hm,ht⟩] at hz
  unfold L
  linear_combination hz


theorem drift_scaled (ha : |a| < 2) (N : ℕ) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
      (x.1.actual c).root (top c x) →
      |x.1.δ| ≤ (c*x.1.m)^N*(x.1.actual c).phaseDefect := by
  obtain ⟨M,_,b,w,he⟩ := pair ha (N+1)
  filter_upwards [he] with c hc
  obtain ⟨v,f,g,_⟩ := hc.2.exists
  filter_upwards [relative ha f g] with x hx hm ht hr
  exact hx hm ht hr.2.1 hr.2.2

end CrossZero.UpperArc.Equator
