module

public import CrossZero.TripleFree

@[expose] public section

/-! If B dominates the square of the upper scale, there is no
lower obstruction at any positive entry on either side. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

def ClearRays (b : Chart (outer M) (8+1)) (c : ℝ) (p : Settings) :=
  Free b c p 0 ∧ Free b c p.flip 0

def remote (a k : ℝ) : Settings := ((0,a),(k,0),(1,0))

lemma rev_remote (a k : ℝ) : revZ (0,remote a k,0) = (0,remote (-a) k,0) := by
  simp [revZ,swap,remote,Settings.flip,Settings.m,Settings.a,Settings.k,Settings.b,
    Settings.g,Settings.δ]

lemma ScaleData.remote_limit (s : ScaleData F P h K d a k)
    (q : FarScale F P h L 0) (c : ℝ) :
    Tendsto (Peak.family c L h P) F (𝓝 (0,remote a k,0)) := by
  have hr : Tendsto (fun i => L i/c) F (𝓝 0) := by simpa using q.small.div_const c
  have hg : Tendsto (fun i => (P i).B/(L i)^2) F (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [q.positive] with i hi
    rw [hi.2,div_self (pow_pos hi.1 2).ne']
  exact hr.prodMk_nhds (((q.ratio.prodMk_nhds s.tilt).prodMk_nhds
    ((s.force.prodMk_nhds q.slow).prodMk_nhds (hg.prodMk_nhds s.small_δ))).prodMk_nhds
    tendsto_const_nhds)

theorem no_stops (s : ScaleData F P h K d a k)
    (q : FarScale F P h L 0) (hc : 0 < c) (hM : Fits M a k) (b : Chart (outer M) (8+1)) :
    ∀ᶠ i in F, ClearRays b c (physical c (h i) (P i) 0).1 := by
  have hl := s.remote_limit q c
  have hr := (revZ_c (s := 1)).continuous.continuousAt.tendsto.comp hl
  rw [rev_remote] at hr
  have hL := b.large_free (p := remote a k) hc hM.1 hM.2.1 rfl rfl
    (by change |(0:ℝ)| < 2;norm_num)
  have hR := b.large_free (p := remote (-a) k) hc hM.1 hM.2.2 rfl rfl
    (by change |(0:ℝ)| < 2;norm_num)
  filter_upwards [hl.eventually hL,hr.eventually hR,s.positive,q.positive,
    Peak.represents (P := P) (h := h) hc (q.positive.mono fun _ hi => hi.1)]
    with i hi hh hp hq hv
  have hm := div_pos hp hq.1
  have hg : (P i).B/L i^2 = 1 := by rw [hq.2,div_self (sq_pos_of_pos hq.1).ne']
  rw [← hv.2]
  refine ⟨hi hv.1 hm hg,?_⟩
  have he := hh hv.1 hm hg
  rw [Function.comp_apply,revZ_zoom] at he
  exact he

end CrossZero.Realization
