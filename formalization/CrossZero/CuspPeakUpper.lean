module

public import CrossZero.CuspPeakBound

@[expose] public section

/-! At fixed ramified time only the coefficient of its logarithm
and the smooth units are differentiated. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {K : Set BasePoint} {N J : ℕ} {b : Chart K (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

def upperLog (J : ℕ) (A B : Foot → ℝ) (x : Foot) :=
  A x*Peak.Z J x.2+B x

lemma log_change {A B : Foot → ℝ} {x : Foot}
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) (J : ℕ) (θ : ℝ) :
    HasDerivAt (upperLog J A B ∘ slide x θ)
      (paramD A θ x*Peak.Z J x.2+paramD B θ x) 0 :=
  ((partial_law ha θ).mul_const (Peak.Z J x.2)).add (partial_law hb θ)

lemma log_tiny {A B Y R : Foot → ℝ} {M : ℝ}
    (hz : Tendsto Z F (𝓝 (0,p,0))) (hd : p.δ = 0)
    (ha : ContDiffAt ℝ 1 A (atLimit p.a p.k,0))
    (hb : ContDiffAt ℝ 1 B (atLimit p.a p.k,0))
    (hM : Tendsto (least w c v Y R ∘ Z) F (𝓝 M))
    (hl : Tendsto (fun i => least w c v Y R (Z i)*scaleD c (Z i)*Real.log (Z i).2.2)
      F (𝓝 0)) (J : ℕ) (ht : Tendsto T F (𝓝 0)) :
    Tiny w c v Y R (upperLog J A B) Z T F := by
  have hx := zoom_lim hz hd
  refine ⟨fun i => paramD A (T i) (zoom (Z i))*Peak.Z J (Z i).2.2+
    paramD B (T i) (zoom (Z i)),?_,?_⟩
  · filter_upwards [hx.eventually (ha.eventually (by simp)),hx.eventually (hb.eventually
      (by simp))] with i hi hj
    exact log_change (hi.differentiableAt one_ne_zero) (hj.differentiableAt one_ne_zero) J (T i)
  have hA := (partial_c ha).tendsto.comp (ht.prodMk_nhds hx)
  have hB := (partial_c hb).tendsto.comp (ht.prodMk_nhds hx)
  have hs := ((scaleD_c (s := 1) c).continuous.tendsto _).comp hz
  have he := hz.fst_nhds.mul (((hl.mul hA).mul_const (-(J:ℝ))).add ((hM.mul hs).mul hB))
  rw [zero_mul] at he
  refine he.congr fun i => ?_
  simp only [Function.comp_apply,Peak.Z]
  ring

def peakA (f : Shot w c v a J) (g : Shot w c v (-a) J) (x : Foot) := gap f g x.1
def peakB (f : Shot w c v a J) (g : Shot w c v (-a) J) (x : Foot) :=
  f.logUnit x - g.logUnit (UpperArc.swap x)
def peakU (f : Shot w c v a J) (g : Shot w c v (-a) J) :=
  upperLog J (peakA f g) (peakB f g)

lemma peakA_c (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ContDiffAt ℝ 1 (peakA f g) (ref a,0) := by
  have hl := (f.u.expo_c.of_le (by norm_num : (1:ℕ∞ω) ≤ 15)).comp (ref a,(0:ℝ))
    (f := Prod.fst) contDiffAt_fst
  have hr := (g.u.expo_c.of_le (by norm_num : (1:ℕ∞ω) ≤ 15)).comp (ref (-a),(0:ℝ))
    (f := Prod.fst) contDiffAt_fst
  rw [ref,← swap_limit] at hr
  exact (hr.comp _ (f := UpperArc.swap) swap_c.contDiffAt).sub hl

lemma peakB_c (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ContDiffAt ℝ 1 (peakB f g) (ref a,0) := by
  have hr := g.logUnit_c.of_le (by norm_num : (1:ℕ∞ω) ≤ 7)
  rw [ref,← swap_limit] at hr
  exact (f.logUnit_c.of_le (by norm_num : (1:ℕ∞ω) ≤ 7)).sub
    (hr.comp _ (f := UpperArc.swap) swap_c.contDiffAt)

lemma shot_station (f : Shot w c v a J) : Station w c v a (-1) :=
  ⟨f.exit,f.norm,_,f.level,f.valid⟩

lemma peak_joined (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    Joined w c v a (-1) f.L g.L :=
  ⟨shot_station f,shot_station g,f.L_c.of_le (by norm_num),g.L_c.of_le (by norm_num),
    f.Lp.le,g.Lp.le⟩

end CrossZero.Cusp
