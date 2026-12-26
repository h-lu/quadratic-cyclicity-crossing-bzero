module

public import CrossZero.TriplePeakCover

@[expose] public section

/-! Positivity of the original derivative comparison on a final
interval of regular heights at a finite saddle. -/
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
open Peak
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

def HighOpen (p : Params) (R : ℝ) :=
  ∀ Q ≥ R, p.regular Q → p.openTurn Q

lemma field_limit (c : ℝ) (hd : q.δ = 0) :
    Tendsto (UpperArc.field c) (𝓝 (0,q,0)) (𝓝 0) := by
  have h := (field_c c).tendsto ((0:ℝ),q,0)
  have he : UpperArc.field c (0,q,0) = 0 := by
    change _ = ((0,0,0,0,0) : Params)
    simp [UpperArc.field,Settings.actual,hd]
  rwa [he] at h

lemma peak_tail (hd : q.δ = 0) (hk : q.k = -1) (f : Shot w c v q.a J)
    (g : Shot w c v (-q.a) J) (R : ℝ) :
    ∀ᶠ z in 𝓝 ((0:ℝ),q,(0:ℝ)), 0 < z.1 → 0 < (zoom z).1.m → z.2.2 = 0 →
      0 < f.endpoint z → 0 < g.endpoint (revZ z) → 0 < gapZ f g z →
      HighOpen (field c z) R → Late (field c z) R := by
  have h₀ := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),q,(0:ℝ))
  rw [Shot.zoom0 hd hk] at h₀
  have hs := ((field_limit c hd).eventually Params.eventually_revG).and
    (h₀.fst_nhds.eventually f.e.equilibrium)
  have hq := ((h₀.eventually (open_near f g (max R 4))).and
    (h₀.eventually (peak_regular f))).and (region_near hd hk f g)
  filter_upwards [peak_extensions hd hk f g,eventually_eventually_nhds.mpr hs,
    eventually_eventually_nhds.mpr hq,h₀.fst_nhds.eventually (f.e.smooth.eventually (by simp))]
    with z ⟨hb,hc,hp⟩ he hh hl hr hm hz hy hy' hg ho
  have hn := hp hz hr hg hy hy'
  have hu : ∀ᶠ y in 𝓝 z, 0 < y.2.2 → (field c y).openTurn (f.top (zoom y)) →
      0 < deriv ((field c y).D 1) (f.top (zoom y)) := by
    filter_upwards [hh,hc.eventually (lt_mem_nhds hn),continuousAt_fst.eventually (lt_mem_nhds hr),
      (zoom_c (s := 1)).continuous.continuousAt.fst.fst.fst.eventually (lt_mem_nhds hm)]
      with y hv ha h₁ h₂ ht hq'
    have h := (hv.2 h₂ ht).actual.mp hq'.passes
    exact peak_increasing (z := y) h h₁ ha
  have ht : ContinuousAt (atTime z) 0 := by unfold atTime;fun_prop
  have heq : atTime z 0 = z := Prod.ext rfl (Prod.ext rfl hz.symm)
  have hu' : Tendsto (atTime z) (𝓝[>] 0) (𝓝 z) := by
    simpa only [heq] using ht.continuousWithinAt (s := Ioi 0) |>.tendsto
  have ha : ContinuousAt (fun t => (J:ℝ)*numerator f g (atTime z t)) 0 :=
    continuousAt_const.mul ((show ContinuousAt (numerator f g) (atTime z 0) by
      rwa [heq]).comp (f := atTime z) ht)
  have hb' : ContinuousAt (peakB f g ∘ atTime z) 0 :=
    (show ContinuousAt (peakB f g) (atTime z 0) by rwa [heq]).comp ht
  have hp' : 0 < (J:ℝ)*numerator f g (atTime z 0) := by
    rw [heq]
    exact mul_pos (by exact_mod_cast f.power) hn
  apply late_of_rate (q := atQ f z) ha hb' hp'
  filter_upwards [hu'.eventually hh,peak_rising f hz hr hm he hl.continuousAt hu,
    self_mem_nhdsWithin] with t ht' h' ht0
  have hL : max R 4 < atQ f z t := (ht'.1.1 hm ht0).1
  obtain ⟨hR,h4⟩ := max_lt_iff.mp hL
  have hreg := ht'.1.2 hm ht0
  rw [actual_zoom] at hreg
  have hopen : (field c z).openTurn (atQ f z t) := ho _ hR.le hreg
  have hboth := (ht'.2 hm ht0).actual.mp hopen.passes
  exact ⟨hR,hopen,h' h4,peak_rate hboth hr hopen⟩

end CrossZero.Realization
