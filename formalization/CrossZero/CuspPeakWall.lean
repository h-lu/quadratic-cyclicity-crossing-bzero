module

public import CrossZero.CuspPeakSlope

@[expose] public section

/-! If the left endpoint weight vanishes while the right is
positive, the derivative has a logarithmic lower bound at the saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w₀ : Record} {I : Filter Record} {A : Record → Zoom} {M t y : ℝ}

def reversedP (g : Shot w c v a J) (z : Zoom) := g.reduced (revZ z)
def price (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  g.reduced (revZ z)*f.shift z

lemma peak_price (hd : p.δ = 0) (hk : p.k = -1)
    (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    ContDiffAt ℝ 6 (price f g) (0,p,0) ∧ ContDiffAt ℝ 6 (surplus f g) (0,p,0) := by
  have h₀ : p.flip.δ = 0 := by simp [hd]
  have hu := (Shot.shift_c hd hk f).of_le (by norm_num : (6:ℕ∞ω) ≤ 7)
  have hr := ((Shot.current_c (p := p.flip) h₀ hk g).of_le (by norm_num : (6:ℕ∞ω) ≤ 8)).comp
    ((0:ℝ),p,(0:ℝ)) (f := revZ) revZ_c.contDiffAt
  have hw := ((Shot.powZ_c (p := p.flip) h₀ hk g).of_le (by norm_num : (6:ℕ∞ω) ≤ 8)).comp
    ((0:ℝ),p,(0:ℝ)) (f := revZ) revZ_c.contDiffAt
  have hg := ((Shot.unit_c (p := p.flip) h₀ hk g).of_le (by norm_num : (6:ℕ∞ω) ≤ 7)).comp
    ((0:ℝ),p,(0:ℝ)) (f := revZ) revZ_c.contDiffAt
  exact ⟨hr.mul hu,((coeffs_c hd hk f g).2.1.mul hr).sub ((hw.mul hg).mul hu)⟩

lemma power_zero_near (hd : p.δ = 0) (hk : p.k = -1) (f : Shot w c v p.a J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), z.2.2 = 0 → f.powZ z = 0 ∧ f.reduced z = f.endpoint z := by
  have hp : 0 < f.u.expo (ref p.a) := by
    rw [f.u.expo0];exact add_pos one_pos (div_pos (pos_pos _) (pos_pos _))
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,(0:ℝ))
  rw [Shot.zoom0 hd hk] at ht
  filter_upwards [ht.fst_nhds.eventually (f.u.expo_c.continuousAt.eventually (lt_mem_nhds hp))]
    with z hz he
  have hw := f.power_vanish z hz
  rw [show atTime z 0 = z by rw [← he];rfl] at hw
  exact ⟨hw,by rw [f.decompose,hw,zero_mul,add_zero]⟩

def Wall (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  ∃ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    ε*price f g (atTime z t) ≤ (J:ℝ)*surplus f g (atTime z t)

lemma peak_wall (hd : p.δ = 0) (hk : p.k = -1)
    (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), z.2.2 = 0 → 0 < g.endpoint (revZ z) → Wall f g z := by
  obtain ⟨h₁,h₂⟩ := peak_price hd hk f g
  have hp : 0 < coeffL f g (0,p,0) := by
    simpa [coeffL,Shot.unit,scaleD,Shot.zoom0 hd hk] using f.Up
  filter_upwards [h₁.eventually (by simp),h₂.eventually (by simp),
    (coeffs_c hd hk f g).2.1.continuousAt.eventually (lt_mem_nhds hp),
    (revZ_c (s := 1)).continuous.continuousAt.eventually
      (power_zero_near (p := p.flip) (by simp [hd]) hk g)] with z hc hs hl hg he hr
  have hh : g.powZ (revZ z) = 0 := (hg he).1
  have hh' : g.reduced (revZ z) = g.endpoint (revZ z) := (hg he).2
  have hu : 0 < (J:ℝ)*surplus f g z := by
    rw [surplus,hh,hh',zero_mul,zero_mul,_root_.sub_zero]
    exact mul_pos (by exact_mod_cast f.power) (mul_pos hl hr)
  have hn : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*price f g z < (J:ℝ)*surplus f g z :=
    ((continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show 0*price f g z < (J:ℝ)*surplus f g z by rwa [zero_mul]))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε,hε,he'⟩ := (eventually_mem_nhdsWithin.and hn).exists
  have ht : Tendsto (atTime z) (𝓝[>] 0) (𝓝 z) := by
    have hu : Continuous (atTime z) := by unfold atTime;fun_prop
    have hv := hu.tendsto 0
    rw [show atTime z 0 = z by rw [← he];rfl] at hv
    exact hv.mono_left nhdsWithin_le_nhds
  have hv := (hc.continuousAt.const_mul ε).eventually_lt (hs.continuousAt.const_mul (J:ℝ)) he'
  exact ⟨ε,hε,(ht.eventually hv).mono fun _ h => h.le⟩

end CrossZero.Cusp
