module

public import CrossZero.TripleCornerRate

@[expose] public section

/-! The sign at the moving edge. At t=0 use the strict
k-infinity test, and at a positive edge use the vanishing of
the left normalized rate. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

variable {t l : ℝ} {z : Zoom} {Z : ι → Zoom} {q : Settings}
open Corner
open Peak (atTime)
variable {g : Corner.Pair w c v}

def edgeAt (g : Corner.Pair w c v) (z : Zoom) := atTime z (g.e.edge (zoom z).1)

lemma edge_limit (hd : q.δ = 0) (hk : q.k = 0) (ha : q.a = 1) (g : Corner.Pair w c v) :
    Tendsto (edgeAt g) (𝓝 ((0:ℝ),q,(0:ℝ))) (𝓝 (0,q,0)) :=
  continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.fst.tendsto.prodMk_nhds
    (g.e.edge_near.comp (Corner.Pair.zoom_t hd hk ha).fst_nhds))

lemma remote_edge (g : Corner.Pair w c v) :
    ∀ᶠ z in 𝓝 ((0:ℝ),remote 1 0,(0:ℝ)), 0 < g.ρ z ∧ 0 < g.pl (edgeAt g z) := by
  have hl := g.pl_c (p := remote 1 0) rfl rfl rfl
  have hr := g.ρ_c (p := remote 1 0) rfl rfl rfl
  have h₁ : 0 < g.pl (0,remote 1 0,0) := by
    rw [Corner.Pair.pl,w.reduced_zero (Nat.succ_pos _)]
    simp [leading,remote,Settings.m,Settings.g]
  have h₂ : 0 < g.ρ (0,remote 1 0,0) := by
    rw [Corner.Pair.ρ,Corner.Pair.radial,atTime,w.reduced_zero (Nat.succ_pos _)]
    simp [leading,remote,Settings.m,Settings.g,Settings.flip]
  exact (hr.continuousAt.eventually (lt_mem_nhds h₂)).and
    ((edge_limit rfl rfl rfl g).eventually (hl.continuousAt.eventually (lt_mem_nhds h₁)))

lemma corner_sign (hd : q.δ = 0) (hk : q.k = 0) (ha : q.a = 1) (g : Corner.Pair w c v) :
    ∀ᶠ z in 𝓝 ((0:ℝ),q,(0:ℝ)), 0 < z.1 → 0 < (zoom z).1.m → (zoom z).1.a = 1 →
      Row (field c z) → 0 < g.ρ z → 0 < g.pl (edgeAt g z) → 0 < g.num (edgeAt g z) := by
  have ht := Corner.Pair.zoom_t hd hk ha
  have hx := ht.fst_nhds
  have hs := ht.comp (edge_limit hd hk ha g)
  have h0 : Tendsto (fun z => ((zoom z).1,(0:ℝ))) (𝓝 ((0:ℝ),q,(0:ℝ))) (𝓝 Corner.tip) :=
    hx.prodMk_nhds tendsto_const_nhds
  filter_upwards [hx.eventually g.initial_zoom,hx.eventually g.d.edge,hx.eventually g.e.signed,
    h0.eventually (g.e.positive g.r.g),hs.eventually (g.E_c.continuousAt.eventually
      (lt_mem_nhds (g.E0.trans_gt one_pos)))] with z hi he hh hj hv hr hm ha' hrow hρ hp
  have hη : g.η (edgeAt g z) = 0 := he
  have hG : g.G (edgeAt g z) < 0 := by
    rcases le_total (g.e.τ (zoom z).1) 0 with hn|hn
    · have hkp : 0 ≤ (zoom z).1.k := neg_nonpos.mp (hh.trans_le
        (mul_nonpos_of_nonpos_of_nonneg hn hj.1.le))
      have hkt : 0 ≤ (field c z).k := by
        rw [← actual_zoom]
        exact mul_nonneg (sq_nonneg _) hkp
      rw [edgeAt,Corner.End.edge,max_eq_left hn]
      exact (hi z rfl ha' hm).2.mpr (hrow.threshold hkt).2
    have hl : g.lrate (zoom (edgeAt g z)) = 0 := by
      change (g.e.edge (zoom z).1-g.e.τ (zoom z).1)*_ = 0
      rw [Corner.End.edge,max_eq_right hn,sub_self,zero_mul]
    rw [Corner.Pair.G,hl,zero_sub]
    exact neg_neg_of_pos (mul_pos (mul_pos
      (show 0 < scaleD c (edgeAt g z) from pow_pos (mul_pos g.scale hr) _) hp) hv)
  rw [g.decompose,hη,zero_mul,add_zero]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hρ) hG

end CrossZero.Realization
