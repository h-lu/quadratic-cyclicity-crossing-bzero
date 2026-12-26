module

public import CrossZero.AnchorLimit

@[expose] public section

/-! The derivative test applies on the whole graph within the band,
including points away from a root of the logarithmic comparison. -/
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
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}
variable {y : ι → Plane}

lemma Approach.fall (e : Approach F Z (face β)) (f : Shot w c v 1 J)
    (g : Shot w c v (-1) J) (he : ∀ᶠ i in F, Both f g (zoom (Z i))) (ht : moderate c F Z) :
    ∀ᶠ i in F, Falling (G f g)
      (balance w c v (scaleD c (Z i)) f.L g.L (peakU f g)) (zoom (Z i)) := by
  have j := peak_joined f g
  obtain ⟨m,hm⟩ := least_lim j.left j.right e.drift e.lim j.L.continuousAt j.R'.continuousAt
    j.L₀ j.R₀
  have hl := hm.mul ht
  rw [mul_zero] at hl
  have hv := peak_estimate (f := f) (g := g) e.drift e.force e.lim
    ((e.point.and he).mono fun _ h => ⟨h.1.1,h.2⟩)
    (hl.congr fun _ => (mul_assoc _ _ _).symm)
  exact hv.falling j e.drift e.lim

lemma top_near (f : Shot w c v 1 J) :
    ∀ᶠ x in 𝓝 (ref 1,(0:ℝ)), 0 < x.1.m → ContDiffAt ℝ 1 f.top x := by
  filter_upwards [continuousAt_fst.eventually (f.e.smooth.eventually (by simp))] with x hx hm
  have he : ContDiffAt ℝ 1 (fun y : Foot => f.e.E y.1) x :=
    (hx.of_le (by norm_num : (1:ℕ∞ω) ≤ 16)).comp x contDiffAt_fst
  have hs : ContDiffAt ℝ 1 (fun y : Foot => y.2 ^ J) x := by fun_prop
  have ht : ContDiffAt ℝ 1 (fun y : Foot => (c*y.1.m)^2) x := by
    unfold Settings.m;fun_prop
  exact (he.sub hs).div ht (pow_pos (mul_pos f.exit.scale hm) 2).ne'

structure OnGraph (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (σ : Space → ℝ)
    (h : ℝ) (x : Plane) : Prop where
  scale : 0 < h
  time : 0 < x.1
  drift : ContDiffAt ℝ 1 σ (input c h x)
  equation : ∀ᶠ y in 𝓝 x, G f g (X c σ h y) = 0
  height : ContDiffAt ℝ 1 f.top (X c σ h x)
  pass : Both f g (X c σ h x)
  opened : (P c σ h x).openTurn (Q f σ h x)
  compare : CompareAt c (h^2) f.top (G f g) (A f g h) (X c σ h x)
  fall : Falling (G f g) (A f g h) (X c σ h x)
  orient : Triple (P c σ h x) (Q f σ h x) →
    0 < deriv (deriv ((P c σ h x).D 1)) (Q f σ h x)

lemma InBand.regular (e : InBand F H y β n) (a : Graph f g σ) (hM : Fits B₀ 1 (-1))
    (hb : β ∈ domain) : ∀ᶠ i in F, OnGraph f g σ (H i) (y i) := by
  have q := e.approach a
  have hq := q.both f g hM hb
  have ht := q.height f
  simp only [pack_zoom] at ht
  obtain ⟨_,_,ho⟩ := oriented_high
  filter_upwards [e.positive,q.point,(e.coord c).eventually (a.smooth.eventually (by simp)),
    (e.coord c).eventually (eventually_eventually_nhds.mpr a.eqn),
    q.coord.eventually (top_near f),hq,q.opened hq,q.coord.eventually (peak_test f g),
    q.fall f g hq (e.bounded a),((e.fields a).prodMk ht).eventually ho,
    e.scale.eventually anchor_near] with i hh hp hs he hu hi hv hd hF hO hR
  simp only [Function.comp_apply,pack_zoom,pack_field f.exit.scale,pack_scale f.exit.scale]
    at hu hi hv hd hF
  exact ⟨hh,hp.2.2,hs,((input_c c _).continuous.tendsto _).eventually he,
    hu (div_pos hh f.exit.scale),hi,hv,hd hi _,hF,fun h' => (hO (hR _ _) h').pos⟩

end CrossZero.Cusp.Anchor
