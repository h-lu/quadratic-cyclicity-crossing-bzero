module

public import CrossZero.JoinFlight

@[expose] public section

/-! A power law for the genuine forward first hit, with smooth
multiplicative unit through the singular boundary. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

structure Law (d : ℝ) extends Chart d where
  E : Params → ℝ
  B : Params → ℝ
  C : Params × ℝ → ℝ
  Ec : ContDiffAt ℝ 10 E (ref d)
  Bc : ContDiffAt ℝ 10 B (ref d)
  Cc : ContDiffAt ℝ 4 C (tip d)
  E0 : E (ref d) = top d
  B0 : B (ref d) = 0
  C0 : 0 < C (tip d)
  alpha_neg : alphaD E d < 0
  drift_pos : 0 < deltaD B d
  zero_line : ∀ᶠ p in 𝓝 (ref d), p.δ = 0 → B p = 0
  domain : ∀ᶠ z in 𝓝 (tip d), Closes z.1 z.2 → z.2 < E z.1
  shot : ∀ᶠ z in 𝓝 (tip d), z.2 < E z.1 →
    z.1.FL z.2 = B z.1 + (E z.1-z.2)^(toChart.expo z.1) * C z

variable {d W U : ℝ}

namespace Transit
variable {c : Transit d} {u : Up c.toForm W}

def exitUnit (g : Gap u) (U : ℝ) (z : Params × ℝ) :=
  (g.A z)^(c.expo z.1) * c.coeff W U (z.1,g.t z)

def out (g : Gap u) (U : ℝ) (z : Params × ℝ) :=
  (max (u.E z.1-z.2) 0)^(c.expo z.1) * exitUnit g U z

set_option maxHeartbeats 700000 in
lemma exitUnit_smooth (g : Gap u) (hp : c.Passage W U) :
    ContDiffAt ℝ 4 (exitUnit g U) (tip d) ∧ 0 < exitUnit g U (tip d) := by
  have hn : ContDiffAt ℝ 4 (fun z : Params × ℝ => c.expo z.1) (tip d) :=
    ContDiffAt.comp (g := c.expo) (f := @Prod.fst Params ℝ) (tip d)
      (c.expoC.of_le (by norm_num)) contDiffAt_fst
  have hc : ContDiffAt ℝ 4 (fun z => c.coeff W U (z.1,g.t z)) (tip d) := by
    have h' : ContDiffAt ℝ 4 (c.coeff W U) ((tip d).1,g.t (tip d)) := by
      rw [g.t0]; exact hp.1
    exact ContDiffAt.comp (g := c.coeff W U) (f := fun z : Params × ℝ => (z.1,g.t z)) (tip d)
      h' (contDiffAt_fst.prodMk (g.tc.of_le (by norm_num)))
  refine ⟨((g.Ac.of_le (by norm_num : (4:ℕ∞ω) ≤ 9)).rpow hn g.pos.ne').mul hc, ?_⟩
  rw [exitUnit,g.t0]
  exact mul_pos (Real.rpow_pos_of_pos g.pos _) hp.2.1

lemma out_smooth (g : Gap u) (hp : c.Passage W U) :
    ContDiffAt ℝ 4 (out g U) (tip d) ∧ out g U (tip d) = 0 := by
  have hn : ContDiffAt ℝ 4 (fun z : Params × ℝ => c.expo z.1) (tip d) :=
    ContDiffAt.comp (g := c.expo) (f := @Prod.fst Params ℝ) (tip d)
      (c.expoC.of_le (by norm_num)) contDiffAt_fst
  have he : ContDiffAt ℝ 4 (fun z : Params × ℝ => u.E z.1) (tip d) :=
    ContDiffAt.comp (g := u.E) (f := @Prod.fst Params ℝ) (tip d)
      (u.Ec.of_le (by norm_num)) contDiffAt_fst
  let f := fun z : Params × ℝ => (u.E z.1-z.2,c.expo z.1)
  have hf : ContDiffAt ℝ 4 f (tip d) := (he.sub contDiffAt_snd).prodMk hn
  have h4 : ((4:ℕ):ℝ) < (f (tip d)).2 := by
    change ((4:ℕ):ℝ) < c.expo (ref d)
    norm_num; linarith [c.expo_large]
  refine ⟨((high_power 4 h4).comp (tip d) (f := f) hf).mul (exitUnit_smooth g hp).1, ?_⟩
  have hx : c.expo (ref d) ≠ 0 := by linarith [c.expo_large]
  simp [out,tip,u.E0,Real.zero_rpow hx]

lemma local_arrival (g : Gap u) (e : Exit c.toForm U) (hp : c.Passage W U) :
    ∀ᶠ z in 𝓝 (tip d), z.2 < u.E z.1 → z.1.FL z.2 = e.floor (z.1,out g U z) := by
  have ho := out_smooth g hp
  have ht : Tendsto (fun z => (z.1,out g U z)) (𝓝 (tip d)) (𝓝 (ref d,0)) := by
    rw [← ho.2]; exact continuousAt_fst.prodMk ho.1.continuousAt
  filter_upwards [g.flies,g.spec,g.tends.eventually hp.2.2,ht.eventually e.arrival]
    with z hf hg hs hq hz
  have h1 : 0 < g.t z := by rw [hg.2.1]; exact mul_pos (sub_pos.mpr hz) hg.2.2
  apply hq _ _ hf
  have he : out g U z = (g.t z)^(c.expo z.1) * c.coeff W U (z.1,g.t z) := by
    rw [out,exitUnit,max_eq_left (sub_nonneg.mpr hz.le),hg.2.1,
      Real.mul_rpow (sub_nonneg.mpr hz.le) hg.2.2.le,mul_assoc]
  rw [he]
  exact hs h1

theorem make_law (g : Gap u) (e : Exit c.toForm U) (hp : c.Passage W U)
    (ha : Allowed c.toForm W) (hw : 2*W < top d) : Nonempty (Law d) := by
  obtain ⟨D,hD,hc,he⟩ := factor_last (n := 8) e.floorC
  let s := fun z : Params × ℝ => (z.1,out g U z)
  have ho := out_smooth g hp
  have hs : ContDiffAt ℝ 4 s (tip d) := contDiffAt_fst.prodMk ho.1
  have es : s (tip d) = (ref d,0) := Prod.ext rfl ho.2
  rw [← es] at hc he hD
  obtain ⟨hu,hu'⟩ := exitUnit_smooth g hp
  let C := fun z => exitUnit g U z * D (s z)
  have hC : ContDiffAt ℝ 4 C (tip d) :=
    hu.mul ((hc.of_le (by norm_num : (4:ℕ∞ω) ≤ 9)).comp (tip d) (f := s) hs)
  have hC0 : 0 < C (tip d) := mul_pos hu' (hD.symm ▸ by rw [es]; exact e.floor_pos)
  refine ⟨⟨c.toChart,u.E,e.B,C,u.Ec,e.BC,hC,u.E0,e.B0,hC0,u.alpha_neg,e.drift_pos,e.on_line,
    g.domain ha hw,?_⟩⟩
  filter_upwards [local_arrival g e hp,hs.continuousAt.eventually he] with z hz h zlt
  change e.floor (z.1,out g U z) = e.B z.1 + out g U z * D (s z) at h
  rw [hz zlt,h]
  rw [out,max_eq_left (sub_nonneg.mpr zlt.le),mul_assoc]

end Transit

theorem law (h : Power.Negative.small d) : Nonempty (Law d) := by
  obtain ⟨c⟩ := transit h
  have ht : Tendsto (fun W : ℝ => (W,W)) (𝓝[>] 0) (𝓝 ((0:ℝ),(0:ℝ))) :=
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds nhdsWithin_le_nhds
  have he : ∀ᶠ W in 𝓝[>] (0:ℝ), 2*W < top d :=
    ((show ContinuousAt (fun W : ℝ => 2*W) 0 by fun_prop).eventually
      (gt_mem_nhds (show (2:ℝ)*0 < top d by linarith [top_large h]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨W,⟨u⟩,⟨e⟩,ha,hp,hw⟩ := ((up c.toForm).and ((exit_sections c.toForm).and
    ((allowed c.toForm).and ((ht.eventually c.passage).and he)))).exists
  obtain ⟨g⟩ := gap u
  exact Transit.make_law (c := c) g e (hp u.pos u.pos) ha hw

end CrossZero.Saddle
