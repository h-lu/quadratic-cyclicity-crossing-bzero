module

public import CrossZero.FiniteStops

@[expose] public section

/-! Critical large-scale stops for the actual test. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {v c T M : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}
  {ι : Type*} {F : Filter ι} {z : ι → Zoom}

lemma test_critical (hs : b.Slow c) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) (h₁ : ∀ᶠ i in F, (z i).2.1.g = 1)
    (hd : p.δ = 0) (hm : p.m = 0) (hg : p.g = 1) :
    (p.b = -2 → Tendsto (fun i => testD c (z i)) F atTop) ∧
    (p.b = 2 → Tendsto (fun i => testD c (z i)) F atBot) := by
  have hl := f.near_weight hd hs
  have hr := g.near_weight (p := p.flip) (by simp [hd]) hs
  have hK : IsCompact (outer M) := isCompact_closedBall _ _
  have hx := valid_pair hd hz f g hv
  have hh := ((hx.mono fun _ h => h.paths.1).and ((hx.mono fun _ h => h.paths.2).and h₁))
  have hf := f.entrance.reg.foot_pos p.a
  have hu := f.entrance.reg.foot_pos (-p.a)
  have hY := limit_left hd hz f
  have hZ := limit_right hd hz g
  let L (i : ι) := logRatio c (z i).1 (leftFoot f (z i)) (rightFoot g (z i))
  let R (i : ι) := rightCost g (z i)-leftCost f (z i)-L i
  have hL := logRatio_limit hd hz f g
  have hj := flightRate_limit hd hz f g
  constructor
  · intro hb
    have ht : Tendsto R F atTop := (hl.critical_pair hr f.exit.scale hK hK hm hd hg hb hf.le hu.le
      hz.fst_nhds hz.snd_nhds.fst_nhds hY hZ hh).2
    refine ((ht.atTop_add hL).atTop_add hj).congr' ?_
    filter_upwards [hx] with i hi
    rw [hi.test]
    unfold R L
    ring
  · intro hb
    have ht : Tendsto R F atBot := (hl.critical_negative hr f.exit.scale hK hK hm hd hg hb hf.le hu.le
      hz.fst_nhds hz.snd_nhds.fst_nhds hY hZ hh).2
    refine ((ht.atBot_add hL).atBot_add hj).congr' ?_
    filter_upwards [hx] with i hi
    rw [hi.test]
    unfold R L
    ring

lemma limit_polynomials [NeBot F] (hd : p.δ = 0) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) :
    (∀ t ≥ p.m * foot p.a p.k T, 0 ≤ quadratic p t) ∧
    (∀ t ≥ p.m * foot (-p.a) p.k T, 0 ≤ quadratic p.flip t) ∧
    (p.m = 0 → p.b^2 ≤ 4*p.g) := by
  have hx := valid_pair hd hz f g hv
  have hY := limit_left hd hz f
  have hZ := limit_right hd hz g
  have hl := hx.mono fun _ hi => hi.paths.1
  have hr := hx.mono fun _ hi => hi.paths.2
  have hj : Tendsto (fun i => (z i).2.1.flip) F (𝓝 p.flip) :=
    ((Settings.flip_c (n := 1)).continuous.tendsto _).comp hz.snd_nhds.fst_nhds
  exact ⟨(Chart.limit_open hz.fst_nhds hz.snd_nhds.fst_nhds hY hl).2.2,
    (Chart.limit_open hz.fst_nhds hj hZ hr).2.2,
    Chart.large_restrict hz.fst_nhds hz.snd_nhds.fst_nhds hY hZ hl hr⟩

end CrossZero.UpperArc
