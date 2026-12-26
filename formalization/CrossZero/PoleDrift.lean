module

public import CrossZero.PoleAxis

@[expose] public section

/-! Flatness of the drift relative to the centre defects for every
actual closure in the simple-root regime. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
open Center

lemma Shot.small (f : Shot w c v a l J) : ∃ R : Family → ℝ, ContDiffAt ℝ 7 R (ref a,0) ∧
    ∀ x : Family, f.tail x = x.1.m^(N+1) * R x := by
  have hi := w.remainder_c (Nat.succ_pos _) (Nat.succ_pos _) f.station.exit f.station.norm
    f.e.ray.pos.le (V := fixedV v) contDiffAt_const
  rw [← show f.entry (ref a,0) = (atLimit a 1,l) from f.entry₀] at hi
  refine ⟨fun x => f.L x^(N+1)*w.remainder c (fixedV v) (f.entry x),
    ((f.L_c.of_le (by norm_num)).pow _).mul
      ((hi.of_le (by norm_num)).comp _ (f := f.entry)
        (f.entry_c.of_le (by norm_num))),fun x => ?_⟩
  rw [Shot.tail,w.split,Shot.entry,mul_pow,mul_assoc];rfl

def difference (f : Leg w c v a) (g : Shot w c v (-a) l J) (x : Family) :=
  f.tail (turnY J x)-g.tail (swap x)

lemma power (f : Leg w c v a) (g : Shot w c v (-a) l J) :
    ∃ R : Family → ℝ, ContDiffAt ℝ 7 R (ref a,0) ∧
      ∀ x : Family, difference f g x = x.1.m^(N+1)*R x := by
  obtain ⟨F,hF,hf⟩ := f.small
  obtain ⟨G,hG,hg⟩ := g.small
  change ContDiffAt ℝ 7 G (tip (-a)) at hG
  rw [← tip_swap] at hG
  change ContDiffAt ℝ 9 F (tip a) at hF
  rw [← Branch.turn_tip a g.power] at hF
  refine ⟨fun x => F (turnY J x)-G (swap x),((hF.of_le (by norm_num)).comp _ (f := turnY J) (turnY_c J).contDiffAt).sub (hG.comp _ (f := swap) swap_c.contDiffAt),fun x => ?_⟩
  rw [difference,hf,hg,mul_sub];rfl

lemma shift_c (f : Leg w c v a) (g : Shot w c v (-a) l J) :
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


lemma split (f : Leg w c v a) (g : Shot w c v (-a) l J) :
    ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 → (x.1.actual c).passes (height c J x) →
      (x.1.actual c).f (height c J x) = x.1.δ * shift b c x + difference f g x := by
  filter_upwards [continuousAt_fst.eventually f.station.exit.floor_split,
    (swap_t a).eventually (continuousAt_fst.eventually g.station.exit.floor_split),
    near f g] with x hx hy hn hm hs ho
  change b.floor c x.1.flip = x.1.flip.δ*b.floorFactor c x.1.flip at hy
  have hv := (hn hm hs).gates.value ho
  rw [hv,passDelta,hx,hy,Settings.flip_δ,shift,difference]
  unfold Leg.tail Leg.entry Shot.tail Shot.entry swap turnY
  ring

lemma vanish_axis (f : Leg w c v a) (g : Shot w c v (-a) l J) :
    ∀ᶠ x in 𝓝 (basePt 1 0,a), Peak.inward x → difference f g (Center.axis c x) = 0 := by
  have ht := (Center.axis_c c a 1 0).tendsto
  rw [axis0] at ht
  filter_upwards [axis_pass f g,axis_exact f g,ht.eventually (split f g)] with x hb he hs hm
  have hv := (hs hm.1 hm.2 (hb hm)).symm.trans (he hm).1
  rwa [show (Center.axis c x).1.δ = 0 from rfl,zero_mul,zero_add] at hv

variable {w : Weight b (N+2)}

lemma relative (ha : 2 < a) (f : Leg w c v a) (g : Shot w c v (-a) l J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 → (x.1.actual c).passes (height c J x) →
      (x.1.actual c).f (height c J x) = 0 →
      |x.1.δ| ≤ (c*x.1.m)^N * (x.1.actual c).phaseDefect := by
  obtain ⟨R,hR,he⟩ := power f g
  have hg : ∀ᶠ x in 𝓝 (basePt 1 0,a), x.1 ∈ Peak.conePos → R (Center.axis c x) = 0 := by
    filter_upwards [vanish_axis f g] with x hx hm
    have hh := hx hm
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (show 0 < (Center.axis c x).1.m from hm.1).ne')
  have hs : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), baseOf x ∈ Peak.conePos → swap x = x → R x = 0 := by
    filter_upwards [continuousAt_fst.fst.snd.eventually (lt_mem_nhds (zero_lt_two.trans ha))] with x hp _ h
    have hh := congrArg (fun y : Family => y.1.a) h
    change x.1.a > 0 at hp
    change x.1.flip.a = x.1.a at hh
    rw [Settings.flip_a] at hh
    linarith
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


def coord (J : ℕ) (x : Family) : Family := (x.1,x.2^((J:ℝ)⁻¹))

lemma coord_t (a : ℝ) (hj : 0 < J) : Tendsto (coord J) (𝓝 (tip a)) (𝓝 (tip a)) := by
  have hc : ContinuousAt (coord J) (tip a) := by
    unfold coord;fun_prop (disch := right;positivity)
  simpa [coord,tip,Real.zero_rpow (by positivity : (J:ℝ)⁻¹ ≠ 0)] using hc.tendsto

lemma turn_coord (hj : 0 < J) (ht : 0 < x.2) : turnY J (coord J x) = x :=
  Prod.ext rfl (Peak.root_pow hj ht)

theorem drift_scaled (ha : 2 < a) (N : ℕ) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
      (x.1.actual c).root (top c x) →
      |x.1.δ| ≤ (c*x.1.m)^N*(x.1.actual c).phaseDefect := by
  obtain ⟨M,_,b,w,he⟩ := pair ha (N+1)
  filter_upwards [he] with c hc
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,l,⟨g⟩⟩ := hJ.exists
  filter_upwards [(coord_t a g.power).eventually (relative ha f g)] with x hx hm ht hr
  have h := hx hm (Real.rpow_pos_of_pos ht _)
  rw [height,turn_coord g.power ht] at h
  exact h hr.2.1 hr.2.2

end CrossZero.UpperArc.Pole
