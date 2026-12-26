module

public import CrossZero.TriplePeak

@[expose] public section

/-! On the escape scale the two last entry labels have distinct
limits. The left one is allowed to be zero. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

open Corner

def EdgeRays (g : Corner.Pair w c v) (p : Settings) :=
  Free b c p (p.m*g.L (p,g.e.edge p)) ∧
    Free b c p.flip (p.flip.m*g.g.R (p,0))

lemma corner_boundary (hM : Fits M 1 0) (hg : 0 ≤ γ)
    (g : Corner.Pair w c v) :
    ∀ᶠ z : Zoom in 𝓝 (0,bounded 1 0 (-1) γ,0), 0 < z.1 → z.2.1.m = 1 →
      0 < g.ρ z → 0 < g.pl (Peak.atTime z (g.e.edge (zoom z).1)) →
      EdgeRays g (zoom z).1 := by
  let q := bounded 1 0 (-1) γ
  let q' := bounded (-1) 0 (-(-1)) γ
  let X (z : Zoom) := (zoom z).1
  let F : Filter Zoom := 𝓝 (0,q,0)
  have hx : Tendsto X F (𝓝 Corner.origin) := by
    have hh := (zoom_c (s := 1)).continuous.tendsto (0,q,0)
    rw [zoom_zero (show q.δ = 0 from rfl)] at hh
    exact hh.fst_nhds
  have ht : Tendsto (fun z => (X z,g.e.edge (X z))) F (𝓝 Corner.tip) :=
    hx.prodMk_nhds (g.e.edge_near.comp hx)
  have hu : Tendsto (fun z => (X z,(0:ℝ))) F (𝓝 Corner.tip) :=
    hx.prodMk_nhds tendsto_const_nhds
  have hl := g.L_t.comp ht
  have hr := g.g.smooth.continuousAt.tendsto.comp hu
  rw [g.g.value] at hr
  have hi : Tendsto (fun z : Zoom => (z.1,z.2.1,g.L (X z,g.e.edge (X z)))) F (𝓝 (0,q,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.fst.tendsto.prodMk_nhds hl)
  have hflip : Tendsto (fun z : Zoom => z.2.1.flip) F (𝓝 q') := by
    have hs := (revZ_c (s := 1)).continuous.tendsto (0,bounded 1 0 (-1) γ,0)
    rw [rev_bound] at hs
    exact hs.snd_nhds.fst_nhds
  have hj : Tendsto (fun z : Zoom => (z.1,z.2.1.flip,g.g.R (X z,0))) F (𝓝 (0,q',1)) :=
    continuousAt_fst.tendsto.prodMk_nhds (hflip.prodMk_nhds hr)
  have h₁ := w.free_near (p := q) (y := 0) hM.1 hM.2.1 rfl rfl le_rfl
    (by change 0 < (2:ℝ)*0- -1;norm_num)
    (by change 0 ≤ (0:ℝ)^2- -1*0+γ;simpa) g.left.exit g.left.norm g.left.level
  have h₂ := w.free_near (p := q') (y := 1) hM.1 hM.2.2 rfl rfl zero_le_one
    (by change 0 < (2:ℝ)*1- -(-1);norm_num)
    (by change 0 ≤ (1:ℝ)^2- -(-1)*1+γ;simpa) g.right.exit g.right.norm g.right.level
  filter_upwards [hi.eventually h₁,hj.eventually h₂,hr.eventually (lt_mem_nhds one_pos),
    ht.eventually (g.f.smooth.continuousAt.eventually (lt_mem_nhds g.f.positive))]
    with z ha hb hv hw hs hm hρ hp
  refine ⟨ha hs hm (mul_nonneg (le_max_left ..) hw.le) hp,?_⟩
  have h' := hb hs hm hv.le hρ
  have he := congrArg Prod.fst (revZ_zoom z)
  change (z.2.1.flip.stretch z.1) = (zoom z).1.flip at he
  rw [← he]
  exact h'

end CrossZero.Realization
