module

public import CrossZero.FiniteDomain

@[expose] public section

/-! The finite-turn test is exactly the difference of the two
bottom slope costs, up to a term converging to zero. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {v c a k T M : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}
  {ι : Type*} {F : Filter ι} {z : ι → Zoom}

def leftCost (f : Side w c v a k T) (z : Zoom) :=
  w.costSlope c v (z.1,z.2.1,leftFoot f z)
def rightCost (g : Side w c v a k T) (z : Zoom) :=
  w.costSlope c v (z.1,z.2.1.flip,rightFoot g z)
def flightRate (f : Side w c v a k T) (g : Side w c v (-a) k T) (z : Zoom) :=
  scaleD c z*(f.logRate (zoom z)-g.logRate (swap (zoom z)))

lemma leftCost_eq (f : Side w c v a k T) (z : Zoom) :
    leftCost f z = f.slopeAction (scaleD c z) (zoom z) := rfl

lemma rightCost_eq (g : Side w c v a k T) (z : Zoom) :
    rightCost g z = g.slopeAction (scaleD c z) (swap (zoom z)) := by
  rw [rightCost,rightFoot,← revZ_zoom]
  rfl

lemma PairZ.test {f : Side w c v a k T} {g : Side w c v (-a) k T} {y : Zoom}
    (h : PairZ f g y) :
    testD c y = rightCost g y - leftCost f y + flightRate f g y := by
  rw [testD,← actual_zoom,heightQ,h.2.2.action,rightCost_eq,leftCost_eq,Side.action,Side.action,
    flightRate]
  ring

lemma flightRate_limit (hd : p.δ = 0) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    Tendsto (fun i => flightRate f g (z i)) F (𝓝 0) := by
  have hl := f.logRate_c.continuousAt.tendsto.comp (limit_zoom hd hz)
  have hr := g.logRate_c.continuousAt.tendsto.comp (limit_swap hd hz)
  have hh := (((scaleD_c (s := 1) c).continuous.tendsto _).comp hz).mul (hl.sub hr)
  rw [show scaleD c (0,p,T) = 0 by simp [scaleD],zero_mul] at hh
  exact hh

lemma logRatio_limit (hd : p.δ = 0) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    Tendsto (fun i => logRatio c (z i).1 (leftFoot f (z i)) (rightFoot g (z i))) F
      (𝓝 (logRatio c 0 (foot p.a p.k T) (foot (-p.a) p.k T))) := by
  have h₁ := f.entrance.reg.foot_pos p.a
  have h₂ := f.entrance.reg.foot_pos (-p.a)
  have hl := limit_left hd hz f
  have hr := limit_right hd hz g
  exact ((((hz.fst_nhds.const_mul c).pow 2).sub_const 1).mul
    ((hr.div hl h₁.ne').log (div_pos h₂ h₁).ne'))

lemma left_stop (hd : p.δ = 0) (hs : b.Slow c) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) {t : ℝ} (ht : 0 < t)
    (he : p.m*foot p.a p.k T ≤ t) (hm : 0 ≤ p.m) (hp : quadratic p t = 0) :
    Tendsto (fun i => leftCost f (z i)) F atTop := by
  have hh := valid_pair hd hz f g hv
  exact ((f.near_weight hd hs).diverges ht he hm hp hz.fst_nhds hz.snd_nhds.fst_nhds
    (limit_left hd hz f) (hh.mono fun _ hi => hi.paths.1)).2

lemma right_stop (hd : p.δ = 0) (hs : b.Slow c) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) {t : ℝ} (ht : 0 < t)
    (he : p.m*foot (-p.a) p.k T ≤ t) (hm : 0 ≤ p.m) (hp : quadratic p.flip t = 0) :
    Tendsto (fun i => rightCost g (z i)) F atTop := by
  have hh := valid_pair hd hz f g hv
  have hj : Tendsto (fun i => (z i).2.1.flip) F (𝓝 p.flip) :=
    ((Settings.flip_c (n := 1)).continuous.tendsto _).comp hz.snd_nhds.fst_nhds
  exact ((g.near_weight (p := p.flip) (by simp [hd]) hs).diverges ht he hm hp hz.fst_nhds hj
    (limit_right hd hz g) (hh.mono fun _ hi => hi.paths.2)).2

end CrossZero.UpperArc
