module

public import CrossZero.TripleRate

@[expose] public section

/-! The full numerator extends continuously through power time
zero, where the positive reduced speeds multiply the exponent gap. -/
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

lemma peak_cont (hd : q.δ = 0) (hk : q.k = -1) (f : Shot w c v q.a J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),q,(0:ℝ)), ContinuousAt f.reduced z ∧ ContinuousAt f.powZ z ∧
      ContinuousAt f.unit z ∧ (z.2.2 = 0 → f.powZ z = 0) := by
  have hp : 0 < f.u.expo (ref q.a) := by
    rw [f.u.expo0]
    exact add_pos one_pos (div_pos (pos_pos _) (pos_pos _))
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),q,(0:ℝ))
  rw [Shot.zoom0 hd hk] at ht
  filter_upwards [(Shot.powZ_c hd hk f).eventually (by simp),
    (Shot.unit_c hd hk f).eventually (by simp),(Shot.endpoint_c hd hk f).eventually (by simp),
    (Shot.shift_c hd hk f).eventually (by simp),
    ht.fst_nhds.eventually (f.u.expo_c.continuousAt.eventually (lt_mem_nhds hp))]
    with z hz hu he hs hp'
  refine ⟨?_,hz.continuousAt,hu.continuousAt,fun hh => ?_⟩
  · have hf : f.reduced = fun x => f.endpoint x + f.powZ x*f.shift x := funext f.decompose
    rw [hf]
    exact he.continuousAt.add (hz.continuousAt.mul hs.continuousAt)
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  rw [Shot.powZ,Frame.weight,show (zoom z).2 = 0 from hh,max_self,
    Real.zero_rpow (mul_pos hj hp').ne']

lemma peak_extensions (hd : q.δ = 0) (hk : q.k = -1) (f : Shot w c v q.a J)
    (g : Shot w c v (-q.a) J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),q,(0:ℝ)), ContinuousAt (peakB f g) z ∧
      ContinuousAt (numerator f g) z ∧ (z.2.2 = 0 → 0 < z.1 → 0 < gapZ f g z →
        0 < f.endpoint z → 0 < g.endpoint (revZ z) → 0 < numerator f g z) := by
  have hv := (revZ_c (s := 1)).continuous
  have hr := hv.tendsto ((0:ℝ),q,(0:ℝ))
  have hg := peak_cont (q := q.flip) (by simp [hd]) (by simp [hk]) g
  filter_upwards [peak_cont hd hk f,hr.eventually hg,(W_c hd hk f g).eventually (by simp)]
    with z ⟨ha,hp,hu,hf⟩ ⟨ha',hp',hu',hg'⟩ hw
  have hr' := ha'.comp (f := revZ) hv.continuousAt
  have hd' := (scaleD_c (s := 1) c).continuous.continuousAt (x := z)
  refine ⟨hd'.mul (hr'.mul ha),?_,fun hz hy hh hl hk' => ?_⟩
  · exact ((((hp'.comp (f := revZ) hv.continuousAt).mul
      (hu'.comp (f := revZ) hv.continuousAt)).mul ha).sub
      ((hp.mul hu).mul hr')).add (((hd'.mul hw.continuousAt).mul hr').mul ha)
  have hw' : W f g z = gapZ f g z := by
    rcases z with ⟨r,p,t⟩
    change t = 0 at hz
    subst t
    exact W_zero ..
  have h₁ := hf hz
  have h₂ : g.powZ (revZ z) = 0 := hg' hz
  rw [Peak.expand,h₁,h₂,hw']
  simpa only [zero_mul,zero_add,add_zero,_root_.sub_zero] using
    mul_pos (mul_pos (mul_pos (show 0 < scaleD c z from pow_pos (mul_pos f.exit.scale hy) _)
      hh) hk') hl

end CrossZero.Realization
